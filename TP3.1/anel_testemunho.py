# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.25.2"
app = marimo.App(width="medium")

with app.setup:
    import marimo as mo
    import z3
    import time as time
    import pdr_lia


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # Exclusão mútua num anel com testemunho

    **Unidade curricular:** Lógica Computacional · **TP3.1**

    $N$ processos estão dispostos num anel. Cada processo $i$ tem três booleanos: $w_i$ (está à espera de entrar na secção crítica), $c_i$ (está na secção crítica) e $t_i$ (tem o **testemunho**). O processo $i$ só entra na secção crítica se tiver o testemunho, e ao sair passa-o ao vizinho $i+1 \pmod N$. O protocolo é **seguro** se nunca houver dois processos em $c$ ao mesmo tempo.

    Pretende-se: **(R1)** modelar o sistema como um SFOTS em Z3, parametrizado por $N$; **(R2)** mostrar que a $k$-indução falha, com o contra-exemplo ao passo indutivo e a razão de ser inalcançável; **(R3)** provar a segurança com o **PDR** e com o algoritmo de **interpolantes e invariantes**, extraindo o invariante e verificando-o de forma independente; **(R4)** estudar a **variante com regeneração do testemunho**, que ambos os algoritmos devem detetar como insegura, com o traço de erro (BMC); **(R5)** comparar PDR, `itp_mc` e Spacer para $N$ crescente.

    O notebook segue esta ordem: modelo, referência por enumeração, BMC, $k$-indução, invariantes, algoritmos, variante, comparação, conclusão e declaração de uso de LLM.

    ## Escolhas de modelação

    **Técnica.** É um problema de **verificação** ("existe uma execução que chega ao erro?"), por isso usamos o **Z3** (tudo em `z3py`) e os algoritmos de *model checking* da disciplina. Há $2^{3N}$ valorações possíveis mas muito menos estados **acessíveis**; é isso que um invariante captura.

    **Vocabulário** (enunciado → código):

    | no enunciado | no código | o que é |
    |---|---|---|
    | $X$ | `S.X` | os $3N$ booleanos do estado atual: `w0 c0 t0 w1 c1 t1 ...` |
    | $X'$ | `S.Xp` | as mesmas variáveis no estado seguinte (nome com `'`) |
    | $I(X)$, $T(X,X')$, $E(X)$ | `S.I`, `S.T`, `S.E` | estado inicial, transição, erro |
    | $X_i$ (cópia) | `S.clone(i)` | cópia das variáveis, para desdobrar traços $X_0, X_1, \ldots$ |
    | $I(Y)$, $E(Y)$, $T(Y,Z)$ | `init_at`, `error_at`, `trans_at` | as mesmas fórmulas sobre outras variáveis |

    **Regras.** Cada uma tem uma guarda e um efeito; o resto do estado fica igual.

    | regra | guarda | efeito |
    |---|---|---|
    | `pedir(i)` | $\neg w_i \wedge \neg c_i$ | $w_i := \top$ |
    | `entrar(i)` | $w_i \wedge t_i$ | $w_i := \bot,\ c_i := \top$ |
    | `sair(i)` | $c_i$ | $c_i := \bot,\ t_i := \bot,\ t_{i+1} := \top$ |
    | `passar(i)` | $\neg w_i \wedge \neg c_i \wedge t_i$ | $t_i := \bot,\ t_{i+1} := \top$ |

    $T$ é a disjunção das regras para todos os $i$ (há não determinismo). No estado inicial só o processo 0 tem o testemunho e tudo o resto é falso. O erro é "existem $i \neq j$ com $c_i \wedge c_j$".

    **Variante com regeneração.** Acrescenta-se `regenerar(i)`, com guarda $w_i \wedge \neg t_i$ e efeito $t_i := \top$: um processo à espera cria um testemunho novo. Isto pode duplicá-lo e a segurança perde-se. O parâmetro `regenera` de `anel` escolhe a versão.

    **Bibliotecas:** `z3`; `pdr_lia` (o PDR do professor, sobre inteiros); `itertools.combinations` (pares de processos no erro); `collections.deque` (fila da BFS); `time`; `marimo`.
    """)
    return


@app.cell
def _():
    from itertools import combinations
    from collections import deque

    return combinations, deque


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## R1 · O SFOTS em Z3, parametrizado por $N$

    **O que se pede:** um SFOTS $\Sigma = \langle X, I, T, E\rangle$ para o anel, construído por uma função de $N$.

    **Como está feito:**

    - A classe `SFOTS` guarda as variáveis `X` e `Xp` e as fórmulas `I`, `T` e `E`. Recebe `init`, `error` e a lista de regras `movs` como **funções**, e não como fórmulas fixas, para poderem ser reaplicadas a outras cópias das variáveis (`clone`). É isso que permite ao BMC, à $k$-indução e aos interpolantes desdobrarem o sistema em $X_0, X_1, \ldots$ sem reescrever o modelo.
    - `anel(N, regenera)` cria as variáveis `w0 c0 t0 w1 c1 t1 ...`. A função `mov(guarda, efeitos)` gera o corpo de cada regra: a guarda e os efeitos são as condições da tabela, e **todas as outras variáveis são copiadas** ($X'_j = X_j$), que é a condição de "o resto fica igual".
    - O sucessor de $i$ é `(i + 1) % N`, que fecha o anel.
    - `S.N` e `S.regenera` ficam guardados no objeto para as funções seguintes.
    """)
    return


@app.cell
def _(combinations):
    # R1
    class SFOTS:
        def __init__(self, nomes, init, movs, error):
            self.nomes = nomes
            self.X = [z3.Bool(n) for n in nomes]         # estado atual
            self.Xp = [z3.Bool(n + "'") for n in nomes]  # estado seguinte
            self.movs = movs
            self._init, self._error = init, error
            self.I = init(self.X)
            self.E = error(self.X)
            self.T = self.trans_at(self.X, self.Xp)

        def clone(self, tag):
            return [z3.Bool(f"{n}@{tag}") for n in self.nomes]

        def init_at(self, Y): return self._init(Y)
        def error_at(self, Y): return self._error(Y)
        def trans_at(self, Y, Z): return z3.Or([f(Y, Z) for _, f in self.movs])

    def anel(N, regenera=False):
        assert N >= 2
        nomes = [f"{v}{i}" for i in range(N) for v in "wct"]    # w0 c0 t0 w1 c1 t1 ...
        w = lambda i: 3*i
        c = lambda i: 3*i + 1
        t = lambda i: 3*i + 2

        def init(X):
            cs = []
            for i in range(N):
                cs += [z3.Not(X[w(i)]), z3.Not(X[c(i)])]
                cs.append(X[t(i)] if i == 0 else z3.Not(X[t(i)]))
            return z3.And(cs)

        def error(X):
            return z3.Or([z3.And(X[c(i)], X[c(j)]) for i, j in combinations(range(N), 2)])

        def mov(guarda, efeitos):
            def f(X, Xp):
                g = [X[j] if v else z3.Not(X[j]) for j, v in guarda.items()]
                e = [Xp[j] if v else z3.Not(Xp[j]) for j, v in efeitos.items()]
                q = [Xp[j] == X[j] for j in range(3*N) if j not in efeitos]
                return z3.And(g + e + q)
            return f

        movs = []
        for i in range(N):
            s = (i + 1) % N
            movs.append((f"pedir({i})",  mov({w(i): False, c(i): False},
                                             {w(i): True})))
            movs.append((f"entrar({i})", mov({w(i): True, t(i): True},
                                             {w(i): False, c(i): True})))
            movs.append((f"sair({i})",   mov({c(i): True},
                                             {c(i): False, t(i): False, t(s): True})))
            movs.append((f"passar({i})", mov({w(i): False, c(i): False, t(i): True},
                                             {t(i): False, t(s): True})))
            if regenera:
                movs.append((f"regenerar({i})", mov({w(i): True, t(i): False},
                                                    {t(i): True}))) 

        S = SFOTS(nomes, init, movs, error)
        S.N = N                    # número de processos
        S.regenera = regenera      # True se inclui a regra regenerar
        return S

    return (anel,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Referência por enumeração (BFS)

    O Z3 responde com confiança mesmo que o modelo esteja errado, por isso precisamos de uma resposta **independente**. `bfs_referencia` explora em Python puro, sem Z3, os estados acessíveis a partir do inicial (pesquisa em largura), com as regras reescritas à mão. Se um estado acessível tem dois processos em $c$, devolve o **traço mais curto** até ele; senão devolve o conjunto de **todos** os estados acessíveis, que depois serve para perguntar "este estado é acessível?". `formatar_estado` e `mostrar_traco` só imprimem: `P0(c,t)` quer dizer que o processo 0 tem $c$ e $t$ verdadeiros e $w$ falso. A BFS só é viável para $N$ pequeno, e é por isso que o resto usa Z3.
    """)
    return


@app.cell
def _(deque):
    def bfs_referencia(N, regenera=False):
        # Estado = tuplo de 3N booleanos: (w0,c0,t0, w1,c1,t1, ...). Posição 3*i+k, k=0:w, 1:c, 2:t
        estado_inicial = tuple(i == 0 and k == 2 for i in range(N) for k in range(3))

        def e_erro(estado):
            # erro = dois ou mais processos na secção crítica
            return sum(estado[3*i + 1] for i in range(N)) >= 2

        def com_alteracoes(estado, alteracoes):
            # copia o estado e altera as posições indicadas ({posição: novo valor})
            novo = list(estado)
            for posicao, valor in alteracoes.items():
                novo[posicao] = valor
            return tuple(novo)

        def sucessores(estado):
            # gera pares (rótulo da regra, novo estado) para todas as regras aplicáveis
            for i in range(N):
                seguinte = (i + 1) % N
                pos_w, pos_c, pos_t = 3*i, 3*i + 1, 3*i + 2
                pos_t_seguinte = 3*seguinte + 2
                espera, critica, testemunho = estado[pos_w], estado[pos_c], estado[pos_t]
                inativo = (not espera) and (not critica)

                if inativo:                                   # pedir
                    yield f"pedir({i})", com_alteracoes(estado, {pos_w: True})
                if espera and testemunho:                     # entrar
                    yield f"entrar({i})", com_alteracoes(estado, {pos_w: False, pos_c: True})
                if critica:                                   # sair
                    yield f"sair({i})", com_alteracoes(
                        estado, {pos_c: False, pos_t: False, pos_t_seguinte: True})
                if inativo and testemunho:                    # passar
                    yield f"passar({i})", com_alteracoes(
                        estado, {pos_t: False, pos_t_seguinte: True})
                if regenera and espera and not testemunho:    # regenerar (só na variante)
                    yield f"regenerar({i})", com_alteracoes(estado, {pos_t: True})

        # pai[estado] = (estado anterior, regra usada); o inicial não tem anterior
        pai = {estado_inicial: None}
        fila = deque([estado_inicial])

        def reconstruir_traco(estado_final):
            traco, atual = [], estado_final
            while pai[atual] is not None:
                anterior, regra = pai[atual]
                traco.append((regra, atual))
                atual = anterior
            traco.append((None, estado_inicial))
            return list(reversed(traco))

        while fila:
            atual = fila.popleft()
            for regra, novo in sucessores(atual):
                if novo not in pai:                  # estado ainda não visto
                    pai[novo] = (atual, regra)
                    if e_erro(novo):
                        return {"seguro": False, "traco": reconstruir_traco(novo),
                                "n_estados": len(pai)}
                    fila.append(novo)

        return {"seguro": True, "traco": None, "n_estados": len(pai),
            "acessiveis": set(pai)}


    def formatar_estado(estado, N):
        # P0(c,t) P1(-) ... : para cada processo, as variáveis que são verdadeiras
        partes = []
        for i in range(N):
            ativas = [nome for k, nome in enumerate("wct") if estado[3*i + k]]
            partes.append(f"P{i}(" + (",".join(ativas) if ativas else "-") + ")")
        return " ".join(partes)


    def mostrar_traco(traco, N):
        for passo, (regra, estado) in enumerate(traco):
            print(f"{passo}: {regra or 'inicial':<14} {formatar_estado(estado, N)}")

    return bfs_referencia, mostrar_traco


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## R4 · BMC e traços de erro

    O **BMC** pergunta ao Z3 se
    $$I(X_0) \wedge T(X_0,X_1) \wedge \cdots \wedge T(X_{k-1},X_k) \wedge E(X_k)$$
    é satisfazível, para $k = 0, 1, 2, \ldots$ por ordem, e por isso o primeiro `sat` dá o traço **mais curto**. As transições ficam no solver e só $E(X_k)$ é posto e retirado a cada tentativa (`push`/`pop`). Um `unsat` só garante ausência de erro **até $K$**: o BMC sozinho não prova segurança. `extrair_traco` converte o modelo numa lista `[(regra, estado), ...]` e `validar_traco` verifica de forma independente que o traço começa em $I$, cada passo cumpre $T$ e o último estado cumpre $E$.
    """)
    return


@app.cell
def _():
    # R4
    def bmc(S, K):
        solver = z3.Solver()
        estados = [S.clone(0)]                    # estados[i] = cópia Xi das variáveis
        solver.add(S.init_at(estados[0]))         # I(X0)
        for k in range(K + 1):
            if k > 0:
                estados.append(S.clone(k))                        # cria Xk
                solver.add(S.trans_at(estados[k-1], estados[k]))  # T(Xk-1, Xk), permanente
            solver.push()                         # ponto de retorno
            solver.add(S.error_at(estados[k]))    # E(Xk), só para esta tentativa
            if solver.check() == z3.sat:
                return extrair_traco(S, solver.model(), estados)
            solver.pop()
        return None

    def extrair_traco(S, modelo, estados, rotulo_inicial=None):
        def valor(variavel):
            return z3.is_true(modelo.eval(variavel, model_completion=True))

        traco = []
        for k, estado_z3 in enumerate(estados):
            estado = tuple(valor(v) for v in estado_z3)
            if k == 0:
                regra = rotulo_inicial
            else:
                aplicaveis = [rotulo for rotulo, formula in S.movs
                              if valor(formula(estados[k-1], estado_z3))]
                regra = " | ".join(aplicaveis)
            traco.append((regra, estado))
        return traco

    def validar_traco(S, traco):
        def valores(variaveis, estado):
            return [(v, z3.BoolVal(b)) for v, b in zip(variaveis, estado)]

        def verdadeiro(formula, *substituicoes):
            return z3.is_true(z3.simplify(z3.substitute(formula, *substituicoes)))

        estados = [estado for _, estado in traco]
        inicio_ok = verdadeiro(S.I, *valores(S.X, estados[0]))
        passos_ok = all(verdadeiro(S.T, *valores(S.X, antes), *valores(S.Xp, depois))
                        for antes, depois in zip(estados, estados[1:]))
        fim_ok = verdadeiro(S.E, *valores(S.X, estados[-1]))
        return inicio_ok and passos_ok and fim_ok

    return bmc, extrair_traco, validar_traco


@app.cell
def _(anel, bfs_referencia, bmc, mostrar_traco, validar_traco):
    print("Estados acessíveis (versão segura):",
          {_n: bfs_referencia(_n)["n_estados"] for _n in [2, 3, 4, 5]})
    print("BMC na versão segura (N=3, K=8):", bmc(anel(3), 8))
    for _n in [2, 3, 4]:
        _sfots = anel(_n, True)
        _traco = bmc(_sfots, 8)
        print(f"variante N={_n}: BMC {len(_traco) - 1} passos, "
              f"BFS {len(bfs_referencia(_n, True)['traco']) - 1} passos, "
              f"traço válido: {validar_traco(_sfots, _traco)}")
    print()
    print("Traço de erro obtido com o BMC (variante, N=2):")
    mostrar_traco(bmc(anel(2, True), 8), 2)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    **Leitura dos testes.**

    - Estados acessíveis da versão segura: $12, 36, 96, 240$ para $N=2,3,4,5$ ($N \cdot 3 \cdot 2^{N-1}$), muito menos do que $2^{3N}$.
    - Na versão segura ($N=3$) o BMC não encontra traço até $K=8$, o que concorda com a BFS (mas só a BFS fecha a questão).
    - Na **variante**, para $N=2,3,4$ o BMC encontra um traço de **5 passos**, igual ao mínimo da BFS, e `validar_traco` confirma que é um traço genuíno. Para $N=2$: `pedir(1)`, `pedir(0)`, `entrar(0)`; depois o processo 1, à espera sem testemunho, faz `regenerar(1)` e `entrar(1)`. Ficam os dois em $c$ porque o testemunho foi duplicado.

    ## R2 · A $k$-indução falha

    A $k$-indução prova $\neg E$ com dois testes. **Base:** não há erro nos primeiros $k$ estados a partir de $I$. **Passo:** não existe um traço de $k+1$ estados que começa num estado **arbitrário** $X_0$, com $\neg E$ em $X_0, \ldots, X_{k-1}$ e $E$ em $X_k$. Se o passo for satisfazível, o modelo é um **contra-exemplo ao passo indutivo**. Não é um erro do protocolo se $X_0$ for **inacessível**: o passo ignora $I$ e pode partir de estados que a execução nunca visita. `k_inducao(S, k)` devolve os dois testes e o contra-exemplo, e `diagnosticar_estado` mede o que esse $X_0$ viola: o número de testemunhos e os processos em $c$ sem testemunho.
    """)
    return


@app.cell
def _(extrair_traco):
    # R2
    def k_inducao(S, k):
        # ---- caso base: BMC com k estados, partindo de I ----
        solver_base = z3.Solver()
        estados = [S.clone(i) for i in range(k)]                 # X0 .. X(k-1)
        solver_base.add(S.init_at(estados[0]))                   # I(X0)
        for i in range(1, k):
            solver_base.add(S.trans_at(estados[i-1], estados[i]))
        solver_base.add(z3.Or([S.error_at(e) for e in estados])) # algum Xi é de erro?
        base_ok = solver_base.check() == z3.unsat                # unsat = não há erro

        # ---- passo indutivo: k estados bons seguidos, depois um mau (X0 arbitrário) ----
        solver_passo = z3.Solver()
        estados = [S.clone(i) for i in range(k + 1)]             # X0 .. Xk
        for i in range(k):
            solver_passo.add(z3.Not(S.error_at(estados[i])))     # Xi é bom
            solver_passo.add(S.trans_at(estados[i], estados[i+1]))
        solver_passo.add(S.error_at(estados[k]))                 # Xk é de erro
        if solver_passo.check() == z3.sat:
            passo_ok = False
            contraexemplo = extrair_traco(S, solver_passo.model(), estados, "arbitrario")
        else:
            passo_ok, contraexemplo = True, None

        return {"k": k, "base": base_ok, "passo": passo_ok,
                "provado": base_ok and passo_ok, "contraexemplo": contraexemplo}


    def diagnosticar_estado(estado, N):
        n_testemunhos = sum(estado[3*i + 2] for i in range(N))
        c_sem_testemunho = [i for i in range(N) if estado[3*i + 1] and not estado[3*i + 2]]
        return n_testemunhos, c_sem_testemunho

    return diagnosticar_estado, k_inducao


@app.cell
def _(anel, bfs_referencia, diagnosticar_estado, k_inducao, mostrar_traco):
    for _n in [2, 3, 4]:
        _ks = [_k for _k in range(1, 9) if k_inducao(anel(_n), _k)["provado"]]
        print(f"N={_n}: a k-indução prova a segurança para k em {_ks}")
    print()
    _sfots = anel(2)
    _acessiveis = bfs_referencia(2)["acessiveis"]
    for _k in [1, 2]:
        _r = k_inducao(_sfots, _k)
        print(f"Contra-exemplo ao passo indutivo (N=2, k={_k}):")
        mostrar_traco(_r["contraexemplo"], 2)
        _x0 = _r["contraexemplo"][0][1]
        print("   X0 acessível?", _x0 in _acessiveis,
              "| (nº de testemunhos, c sem testemunho) =", diagnosticar_estado(_x0, 2))
        print()
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    **Leitura dos testes.**

    - Para $N=2$ a $k$-indução só prova a segurança para $k \ge 5$; para $N=3$ e $N=4$ **não prova para nenhum $k \le 8$**. Não serve para este problema.
    - Os dois contra-exemplos de $N=2$ têm $X_0$ **inacessível** (segundo a BFS) e cada um viola uma propriedade diferente:
      - $k=1$: `P0(w,t) P1(w,c)`. O processo 1 está em $c$ **sem testemunho** e o 0 tem-no, e `entrar(0)` leva a dois em $c$. Viola $c_i \Rightarrow t_i$.
      - $k=2$: `P0(w,t) P1(w,t)`. **Dois testemunhos**; ambos entram. Viola "exatamente um testemunho".
    - O protocolo preserva as duas propriedades desde $I$, por isso estes estados nunca são alcançados. A $k$-indução, que parte de um estado arbitrário, não as conhece. A segurança precisa de um **invariante mais forte** que $\neg E$, que é o que o resto do trabalho procura.

    ## R3 · Invariantes indutivos e verificação independente

    Quando um algoritmo diz "seguro", extraímos o invariante e verificamo-lo **sem confiar no algoritmo**. Uma fórmula $\mathit{inv}$ é um invariante indutivo que prova a segurança se três testes derem `unsat`:

    | teste | fórmula | significa |
    |---|---|---|
    | `inicial` | $I \wedge \neg \mathit{inv}$ | os estados iniciais satisfazem $\mathit{inv}$ |
    | `indutivo` | $\mathit{inv} \wedge T \wedge \neg \mathit{inv}'$ | $T$ preserva $\mathit{inv}$ |
    | `separa_erro` | $\mathit{inv} \wedge E$ | $\mathit{inv}$ exclui o erro |

    `e_invariante(S, inv)` corre os três num solver novo, usando só `S.I`, `S.T`, `S.E` e a fórmula ($\mathit{inv}'$ obtém-se trocando cada $x_j$ por $x'_j$). É o **verificador comum**: os invariantes do Spacer, do PDR e do `itp_mc` passam todos por ele.

    **Invariante escrito à mão.** Os contra-exemplos sugerem-no: (1) há pelo menos um testemunho, (2) há no máximo um, (3) $c_i \Rightarrow t_i$ para todo o $i$. Implica a segurança (dois em $c$ teriam dois testemunhos, contra (2)) e é indutivo: `sair` e `passar` só movem o testemunho, `entrar` precisa dele, `pedir` não toca em $t$ nem em $c$. Serve de termo de comparação para os invariantes que os algoritmos encontram sozinhos.
    """)
    return


@app.function
# R3
def e_invariante(S, inv):
    # inv escrito sobre o estado seguinte: troca cada variável X[j] por Xp[j]
    inv_seguinte = z3.substitute(inv, *zip(S.X, S.Xp))

    def e_insatisfazivel(*formulas):
        solver = z3.Solver()
        solver.add(*formulas)
        return solver.check() == z3.unsat

    inicial = e_insatisfazivel(S.I, z3.Not(inv))                    # I ∧ ¬inv
    indutivo = e_insatisfazivel(inv, S.T, z3.Not(inv_seguinte))     # inv ∧ T ∧ ¬inv'
    separa_erro = e_insatisfazivel(inv, S.E)                        # inv ∧ E

    return {"inicial": inicial, "indutivo": indutivo, "separa_erro": separa_erro,
            "e_invariante": inicial and indutivo and separa_erro}


@app.cell
def _(combinations):
    # Invariante à mão - bónus
    def invariante_manual(S):
        testemunhos = [S.X[3*i + 2] for i in range(S.N)]   # t_i
        criticas = [S.X[3*i + 1] for i in range(S.N)]      # c_i
        pelo_menos_um = z3.Or(testemunhos)
        no_maximo_um = z3.And([z3.Not(z3.And(testemunhos[i], testemunhos[j]))
                               for i, j in combinations(range(S.N), 2)])
        critica_implica_testemunho = z3.And([z3.Implies(criticas[i], testemunhos[i])
                                             for i in range(S.N)])
        return z3.And(pelo_menos_um, no_maximo_um, critica_implica_testemunho)

    return (invariante_manual,)


@app.cell
def _(anel, invariante_manual):
    for _n in [2, 3, 4, 5]:
        _sfots = anel(_n)
        print(f"N={_n} invariante manual passa no e_invariante:",
              e_invariante(_sfots, invariante_manual(_sfots))["e_invariante"])
    _sfots = anel(3)
    print("só ¬E:", e_invariante(_sfots, z3.Not(_sfots.E)))
    _so_c_implica_t = z3.And([z3.Implies(_sfots.X[3*_i + 1], _sfots.X[3*_i + 2]) for _i in range(3)])
    print("só c_i implica t_i:", e_invariante(_sfots, _so_c_implica_t))
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    **Leitura dos testes.** O invariante manual passa os três testes para $N=2,3,4,5$. Os contra-testes mostram que **as duas ideias têm de ir juntas**: só $\neg E$ **não é indutivo** (é a razão da falha da $k$-indução), e só $c_i \Rightarrow t_i$ é indutivo mas **não exclui o erro** (com dois testemunhos, dois processos podem estar em $c$).

    ## Algoritmo 1 · Spacer (cláusulas de Horn)

    O Spacer procura **diretamente o invariante**. Declara-se um predicado desconhecido $\mathit{Inv}$ e três cláusulas de Horn:
    $$\forall X.\ I \Rightarrow \mathit{Inv}(X) \qquad \forall X,X'.\ \mathit{Inv}(X) \wedge T \Rightarrow \mathit{Inv}(X') \qquad \forall X.\ \mathit{Inv}(X) \wedge E \Rightarrow \bot$$
    São os três testes de `e_invariante`. O resultado `sat` quer dizer que existe um $\mathit{Inv}$ (o sistema é seguro) e o modelo dá a sua definição; `unsat` quer dizer que não existe (o sistema é inseguro). A definição lê-se com `modelo.eval(Inv(X))` **sem** `model_completion=True`: com ele o Z3 preenche o que ficou em aberto com valores por omissão e devolvia `True`, que não é o invariante. `n_lemas` é o número de conjuntos da conjunção (a dimensão do invariante) e `estatisticas` serve para o R5.
    """)
    return


@app.cell
def _():
    def spacer_direto(S, timeout_ms=60000):
        Inv = z3.Function("Inv", *([z3.BoolSort()] * len(S.X)), z3.BoolSort())
        inv_estado = Inv(*S.X)              # Inv(X)
        inv_estado_seguinte = Inv(*S.Xp)    # Inv(X')

        clausula_inicial = z3.ForAll(S.X, z3.Implies(S.I, inv_estado))
        clausula_indutiva = z3.ForAll(S.X + S.Xp,
                                      z3.Implies(z3.And(inv_estado, S.T), inv_estado_seguinte))
        clausula_erro = z3.ForAll(S.X, z3.Implies(z3.And(inv_estado, S.E), z3.BoolVal(False)))

        solver = z3.SolverFor("HORN")
        solver.set("engine", "spacer")
        solver.set("timeout", timeout_ms)
        # as mesmas opções que o solve_horn do notebook das aulas usa por omissão:
        solver.set("xform.inline_eager", False)
        solver.set("xform.inline_linear", False)
        solver.set("xform.slice", False)
        solver.add(clausula_inicial, clausula_indutiva, clausula_erro)

        inicio = time.perf_counter()
        resultado = solver.check()
        tempo = time.perf_counter() - inicio

        modelo, invariante, n_lemas = None, None, None
        if resultado == z3.sat:
            modelo = solver.model()
            invariante = z3.simplify(modelo.eval(inv_estado))  
            n_lemas = len(invariante.children()) if z3.is_and(invariante) else 1

        try:
            estat = solver.statistics()
            estatisticas = {chave: estat.get_key_value(chave) for chave in estat.keys()}
        except Exception:
            estatisticas = {}

        return {"resultado": str(resultado), "invariante": invariante, "n_lemas": n_lemas,
                "tempo": tempo, "estatisticas": estatisticas, "modelo": modelo}


    def implica(a, b):
        """True se a => b é válida (isto é, a ∧ ¬b é insatisfazível)."""
        solver = z3.Solver()
        solver.add(a, z3.Not(b))
        return solver.check() == z3.unsat

    return implica, spacer_direto


@app.cell
def _(anel, invariante_manual, spacer_direto):
    _sfots = anel(2)
    print("Invariante do Spacer, N=2 (um lema por linha):")
    for _lema in spacer_direto(_sfots)["invariante"].children():
        print("  ", _lema)
    print("\nInvariante manual, N=2:")
    for _parte in invariante_manual(_sfots).children():
        print("  ", _parte)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    **O que dizem os invariantes ($N=2$).**

    O invariante do **Spacer** tem 4 lemas, que se lêem diretamente como regras do protocolo:

    | lema | leitura |
    |---|---|
    | $\neg c_0 \vee \neg c_1$ | os dois processos **nunca** estão ambos na secção crítica (é a propriedade de segurança, escrita como lema) |
    | $\neg t_0 \vee \neg t_1$ | **no máximo um testemunho** |
    | $\neg c_0 \vee \neg t_1$ | se o processo 0 está em $c$, o processo 1 **não** tem o testemunho |
    | $\neg c_1 \vee \neg t_0$ | se o processo 1 está em $c$, o processo 0 **não** tem o testemunho |

    O invariante **manual** diz: há pelo menos um testemunho ($t_0 \vee t_1$), há no máximo um ($\neg(t_0 \wedge t_1)$), e quem está em $c$ tem o testemunho ($c_i \Rightarrow t_i$).

    **São invariantes diferentes, e ambos servem.** O do Spacer é mais **fraco**: não exige "pelo menos um testemunho" nem "$c_i \Rightarrow t_i$", por isso admite, por exemplo, um estado com $c_0$ e nenhum testemunho. Esse estado não é alcançável, mas é inofensivo, porque o invariante continua a ser fechado por $T$ e a excluir o erro. Isto é coerente com a matriz de comparação do bónus (o manual implica o do Spacer, mas não ao contrário). O que interessa para a segurança é só ter um invariante **indutivo que exclui $E$**, e o Spacer encontra o mais pequeno que consegue (13 nós em $N=2$).
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Algoritmo 2 · PDR (`pdr_lia.py`)

    O PDR (*property directed reachability*) constrói o invariante **por tentativas**, sem desdobrar o sistema. Mantém uma sequência de *frames* $F_0, F_1, \ldots, F_N$, cada um um conjunto de **lemas** que sobre-aproxima os estados alcançáveis em até $i$ passos. Em cada iteração tenta bloquear estados que chegam ao erro (as *obrigações de prova*) e **generaliza** o lema, usando projeção baseada em modelos (MBP), em vez de bloquear um só estado. Termina quando dois frames consecutivos coincidem: esse conjunto de lemas é o invariante. Se uma obrigação recua até ao estado inicial, há um contra-exemplo.

    **O PDR do professor trabalha sobre inteiros** (programas descritos como autómatos de controlo de fluxo, CFA), e o nosso modelo é booleano. Por isso `para_cfa` traduz o SFOTS:

    - cada booleano $b$ passa a um inteiro $x$ com $x \in \{0,1\}$, e "$b$" lê-se "$x = 1$";
    - há três locais: `system` (inicial), `do` (onde o sistema trabalha) e `error`; e três arestas:
      - `system → do`: $I(X')$;
      - `do → do`: $T(X, X')$;
      - `do → error`: $E(X)$ com $X' = X$;
    - **em todas as arestas que escrevem $X'$ acrescenta-se o domínio $0 \le x' \le 1$.** Sem isto, o PDR podia escolher valores como $x' = 5$, que não correspondem a nenhum estado booleano, e encontrar erros ou lemas que não existem no modelo original.

    O invariante devolvido é o do local `do`, em inteiros; `invariante_inteiro_para_booleano` troca cada $x$ por `If(b, 1, 0)` para voltar às variáveis booleanas, e aí passa pelo **mesmo** `e_invariante` que os outros. O `e_modelo` do `pdr_lia` é uma segunda verificação, sobre o CFA, e o resultado só conta como verificado se as duas passarem.

    `pdr_verifica` devolve o veredicto, o tempo, o número de *frames* atingido (as "iterações" do R5), o número de obrigações de prova, o invariante e a sua dimensão. O PDR tem **variabilidade entre execuções** (a ordem em que o Z3 devolve modelos muda as obrigações e os lemas, e portanto o tempo), mas o veredicto não muda.

    A primeira célula corre o notebook do professor (`pdr_lia.app.run()`) só para importar as suas definições (`CFA`, `PDR`, `e_modelo`).
    """)
    return


@app.cell
def _():
    _saidas, _definicoes = pdr_lia.app.run()
    CFA_lia = _definicoes["CFA"]
    PDR_lia = _definicoes["PDR"]
    e_modelo_lia = _definicoes["e_modelo"]
    concretiza_lia = _definicoes["concretiza"]
    return CFA_lia, PDR_lia, e_modelo_lia


@app.cell
def _(CFA_lia, PDR_lia, e_modelo_lia):
    def para_cfa(S):
        X_int = [z3.Int(nome) for nome in S.nomes]            # estado atual, em inteiros
        Xp_int = [z3.Int(nome + "'") for nome in S.nomes]     # estado seguinte, em inteiros

        # substituições bool -> (inteiro == 1)
        sobre_atual = [(b, x == 1) for b, x in zip(S.X, X_int)]
        sobre_seguinte = [(b, x == 1) for b, x in zip(S.Xp, Xp_int)]
        inicial_no_seguinte = [(b, x == 1) for b, x in zip(S.X, Xp_int)]   # I(X) lida sobre X'

        dominio_seguinte = z3.And([z3.And(0 <= x, x <= 1) for x in Xp_int])  # 0 <= x' <= 1
        copia_do_estado = z3.And([xp == x for x, xp in zip(X_int, Xp_int)])  # X' = X

        ramos = {
            ("system", "do"): z3.And(z3.substitute(S.I, *inicial_no_seguinte), dominio_seguinte),
            ("do", "do"): z3.And(z3.substitute(S.T, *sobre_atual, *sobre_seguinte), dominio_seguinte),
            ("do", "error"): z3.And(z3.substitute(S.E, *sobre_atual), copia_do_estado, dominio_seguinte),
        }
        return CFA_lia(S.nomes, ramos, "SFOTS do anel com testemunho traduzido para inteiros")


    def invariante_inteiro_para_booleano(S, invariante_inteiro):
        pares = [(z3.Int(nome), z3.If(b, 1, 0)) for nome, b in zip(S.nomes, S.X)]
        return z3.substitute(invariante_inteiro, *pares)


    def pdr_verifica(S, max_N=20, max_passos=5000, generalizar=True):
        cfa = para_cfa(S)
        pdr = PDR_lia(cfa, generalizar=generalizar, max_N=max_N, max_passos=max_passos)

        inicio = time.perf_counter()
        resultado, testemunha = pdr.resolve()
        tempo = time.perf_counter() - inicio

        saida = {"resultado": resultado, "tempo": tempo, "frames": pdr.N, "obrigacoes": pdr.passos,
                 "invariante": None, "invariante_int": None, "n_lemas": None,
                 "e_modelo_cfa": None, "caminho": None, "passos_traco": None}
        if resultado == "sat":
            invariante_int = testemunha["do"]                      # invariante do local de trabalho
            saida["invariante_int"] = invariante_int
            saida["invariante"] = invariante_inteiro_para_booleano(S, invariante_int)
            saida["n_lemas"] = len(invariante_int.children()) if z3.is_and(invariante_int) else 1
            saida["e_modelo_cfa"] = e_modelo_lia(cfa, testemunha)
        elif resultado == "unsat":
            saida["caminho"] = testemunha                          # ["system","do",...,"do","error"]
            saida["passos_traco"] = len(testemunha) - 3            # só contam as arestas do -> do
        return saida

    return (pdr_verifica,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Algoritmo 3 · Interpolantes e invariantes

    ### Interpolantes de Craig via CHCs

    Se $A \wedge B$ é insatisfazível, um **interpolante** é uma fórmula $C$ tal que $A \Rightarrow C$, $C \wedge B$ é insatisfazível, e $C$ só usa variáveis **comuns** a $A$ e $B$. Resume "o que $A$ diz que importa para $B$".

    `interpolante(A, B)` calcula-o com o Spacer: declara-se um predicado desconhecido $\mathit{Itp}$ sobre as variáveis partilhadas e duas cláusulas, $A \Rightarrow \mathit{Itp}$ e $\mathit{Itp} \Rightarrow \neg B$. Se o Spacer responde `sat`, o modelo dá $\mathit{Itp}$, e se houver quantificadores elimina-se com `qe`. Se $A \wedge B$ for satisfazível, não há interpolante e a função devolve `"unsat"`. Foi preciso **adaptar** a função do professor a booleanos (`variaveis_livres`), porque a original só recolhia variáveis inteiras. `e_interpolante` verifica de forma independente as três propriedades (as duas implicações e o uso exclusivo de variáveis comuns).

    **Testes.** (1) Um exemplo pequeno, $A = x \wedge (x \Rightarrow y)$ e $B = \neg y \wedge z$, em que o interpolante esperado é $y$. (2) No anel seguro, com $A = I(X_0) \wedge T(X_0,X_1)$ e $B = T(X_1,X_2) \wedge T(X_2,X_3) \wedge (E(X_1) \vee E(X_2) \vee E(X_3))$. A única variável comum é o estado $X_1$, e o interpolante é um **majorante** dos estados alcançáveis em 1 passo que não chega ao erro em 3. (3) Na variante com regeneração existe um traço de 5 passos, logo $A \wedge B$ é satisfazível e **não deve haver interpolante**.
    """)
    return


@app.cell
def _():
    def variaveis_livres(formula):
        vistas, encontradas = set(), {}
        por_visitar = [formula]
        while por_visitar:
            f = por_visitar.pop()
            if f.get_id() in vistas:
                continue
            vistas.add(f.get_id())
            if z3.is_const(f) and f.decl().kind() == z3.Z3_OP_UNINTERPRETED:
                encontradas[f.get_id()] = f
            por_visitar.extend(f.children())
        return sorted(encontradas.values(), key=lambda v: v.decl().name())


    def interpolante(A, B, timeout_ms=60000):
        variaveis_A = variaveis_livres(A)
        variaveis_B = variaveis_livres(B)
        ids_de_B = {v.get_id() for v in variaveis_B}
        partilhadas = [v for v in variaveis_A if v.get_id() in ids_de_B]

        # Itp é o predicado desconhecido, com um argumento por variável partilhada
        Itp = z3.Function("Itp", *[v.sort() for v in partilhadas], z3.BoolSort())
        itp_aplicado = Itp(*partilhadas)

        def para_todo(variaveis, corpo):      # ForAll não aceita lista vazia de variáveis
            return z3.ForAll(variaveis, corpo) if variaveis else corpo

        clausula_A = para_todo(variaveis_A, z3.Implies(A, itp_aplicado))
        clausula_B = para_todo(variaveis_B, z3.Implies(itp_aplicado, z3.Not(B)))

        solver = z3.SolverFor("HORN")
        solver.set("engine", "spacer")
        solver.set("timeout", timeout_ms)
        solver.set("xform.inline_eager", False)    # as mesmas opções do solve_horn do professor
        solver.set("xform.inline_linear", False)
        solver.set("xform.slice", False)
        solver.add(clausula_A, clausula_B)

        resultado = solver.check()
        if resultado == z3.sat:
            formula = solver.model().eval(itp_aplicado)            # sem model_completion
            if tem_quantificadores(formula):                        # só eliminamos se houver
                formula = z3.Tactic("qe")(formula).as_expr()           # elimina quantificadores, se houver
            return "sat", z3.simplify(formula)
        return str(resultado), None


    def e_interpolante(A, B, itp):
        def e_insatisfazivel(*formulas):
            solver = z3.Solver()
            solver.add(*formulas)
            return solver.check() == z3.unsat

        ids_A = {v.get_id() for v in variaveis_livres(A)}
        ids_B = {v.get_id() for v in variaveis_livres(B)}
        ids_itp = {v.get_id() for v in variaveis_livres(itp)}
        return {"A_implica_itp": e_insatisfazivel(A, z3.Not(itp)),
                "itp_e_B_insatisfazivel": e_insatisfazivel(itp, B),
                "so_variaveis_comuns": ids_itp <= (ids_A & ids_B)}


    def cadeia_de_transicoes(S, estados):
        partes = [S.trans_at(estados[i], estados[i + 1]) for i in range(len(estados) - 1)]
        return z3.And(partes) if partes else z3.BoolVal(True)

    def tem_quantificadores(formula):
        if z3.is_quantifier(formula):
            return True
        return z3.is_app(formula) and any(tem_quantificadores(f) for f in formula.children())

    return (
        cadeia_de_transicoes,
        e_interpolante,
        interpolante,
        tem_quantificadores,
    )


@app.cell
def _(anel, cadeia_de_transicoes, e_interpolante, interpolante):
    # Teste 1: exemplo pequeno com booleanos. Esperado: interpolante equivalente a y
    _x, _y, _z = z3.Bools("x y z")
    _A1 = z3.And(_x, z3.Implies(_x, _y))
    _B1 = z3.And(z3.Not(_y), _z)
    _estado1, _itp1 = interpolante(_A1, _B1)
    print("teste 1:", _estado1, "|", _itp1, "|", e_interpolante(_A1, _B1, _itp1))
    print()

    # Teste 2: no anel seguro. A = I(X0) ∧ T(X0,X1); B = T(X1,X2) ∧ T(X2,X3) ∧ (E(X1) ∨ E(X2) ∨ E(X3))
    # O erro não é alcançável, logo A ∧ B é insatisfazível e o interpolante é um majorante dos estados de X1
    for _n in [2, 3]:
        _sfots = anel(_n)
        _estados = [_sfots.clone(i) for i in range(4)]
        _A = z3.And(_sfots.init_at(_estados[0]), cadeia_de_transicoes(_sfots, _estados[:2]))
        _B = z3.And(cadeia_de_transicoes(_sfots, _estados[1:]),
                    z3.Or([_sfots.error_at(e) for e in _estados[1:]]))
        _estado, _itp = interpolante(_A, _B)
        print(f"teste 2, N={_n}: {_estado}")
        if _itp is not None:
            print("   ", e_interpolante(_A, _B, _itp))
            if _n == 2:
                print("    interpolante:", _itp)
    print()

    # Teste 3: na variante com regeneração existe um traço de 5 passos, logo A ∧ B é satisfazível
    _sfots = anel(2, regenera=True)
    _estados = [_sfots.clone(i) for i in range(6)]
    _A = z3.And(_sfots.init_at(_estados[0]), cadeia_de_transicoes(_sfots, _estados[:2]))
    _B = z3.And(cadeia_de_transicoes(_sfots, _estados[1:]), _sfots.error_at(_estados[5]))
    print("teste 3 (variante, N=2):", interpolante(_A, _B))
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    **Leitura dos testes.**

    - Teste 1: o interpolante é $y$, como esperado, e passa as três verificações.
    - Teste 2 (anel seguro): existe interpolante para $N=2$ e $N=3$, e passa as três verificações. Para $N=2$ é
      $(\neg t_0 \vee \neg t_1) \wedge \neg c_0 \wedge \neg c_1$ sobre $X_1$: depois de um passo há **no máximo um testemunho e ninguém na secção crítica**. É um majorante, mais grosseiro do que o invariante completo, mas suficiente para bloquear o erro nos passos seguintes. Repara que já aparece a ideia de "no máximo um testemunho" do invariante manual.
    - Teste 3 (variante, $N=2$): `("unsat", None)`, ou seja, **não há interpolante**, porque $A \wedge B$ é satisfazível (o traço de 5 passos existe). É este o sinal que o algoritmo seguinte usa para concluir que o sistema é inseguro.

    ### O algoritmo `itp_mc` (1.ª parte do Capítulo 4)

    Desdobra-se o sistema nos dois sentidos: $R_n = I(X_0) \wedge T(X_0,X_1) \wedge \cdots \wedge T(X_{n-1},X_n)$ descreve os traços de $n$ passos a partir de $I$, e $U_m = E(Y_0) \wedge T(Y_1,Y_0) \wedge \cdots \wedge T(Y_m,Y_{m-1})$ os de $m$ passos que **acabam** em $E$. A pergunta $Q_{n,m} = R_n \wedge (X_n = Y_m) \wedge U_m$ é satisfazível se e só se há um traço de $I$ a $E$ com $n+m$ transições. O algoritmo, começando em $(n,m) = (0,0)$, repete:

    1. se $I \wedge E$ é satisfazível: **inseguro**;
    2. se $Q_{n,m}$ é satisfazível: **inseguro**, com um traço de $n+m$ passos;
    3. senão, calcula o interpolante $C$ de $A = R_n \wedge (X_n = Y_m)$ e $B = U_m$: $C$ sobre-aproxima os estados a $n$ passos de $I$ e não chega ao erro em $m$ passos;
    4. se $C$ é invariante de $T$ ($C \wedge T \wedge \neg C'$ insatisfazível): **seguro**;
    5. senão, *rotina do majorante*: $S \leftarrow C$ e, enquanto possível, calcula-se o interpolante $C^*$ dos sucessores de $S$ e atualiza-se $S \leftarrow S \vee C^*$; se $C^* \Rightarrow S$, então $S$ é invariante: **seguro**;
    6. senão, incrementa **um** dos índices ($n$ ou $m$) e volta ao passo 2.

    A **estratégia** escolhe qual índice se incrementa (`"alternada"`, `"só n"`, `"só m"`). Usamos `"só m"` por omissão, porque foi a mais estável nos testes. O resultado de `itp_mc_certificado` é um **certificado** $(S, n, m)$ e `verifica_certificado` confirma que: $S$ é invariante de $T$; $R_n \Rightarrow S$; $U_m$ e $S$ são incompatíveis; e não há traços de $I$ a $E$ com menos de $n+m$ transições.

    ### Completar o certificado num invariante

    O certificado **não é ainda um invariante** no sentido de `e_invariante`: $S$ é fechado por $T$ e contém os estados a $n$ passos, mas pode conter estados de erro (só é incompatível com os que chegam ao erro em *exatamente* $m$ passos). `completa_invariante` constrói
    $$\mathit{inv} = (R_0 \vee \cdots \vee R_{n-1}) \ \vee\ (S \wedge \neg \mathit{Pre}_0 \wedge \cdots \wedge \neg \mathit{Pre}_{m-1})$$
    com $R_k$ os estados alcançáveis em exatamente $k$ passos e $\mathit{Pre}_j$ os que chegam ao erro em exatamente $j$ passos, calculados com imagens (`imagem_seguinte`, `imagem_anterior`) via $\exists$ e `qe`. Passa nos três testes de `e_invariante`, porque o certificado garante que não há traços mais curtos que $n+m$.

    O preço é alto: a dimensão do invariante completo cresce depressa com $N$ (31, 561 e 7344 nós para $N=2,3,4$), enquanto o majorante $S$ fica na mesma ordem de grandeza do invariante do Spacer (15, 39 e 58 nós, contra 13, 25 e 41). Por isso, a partir de $N=5$ só usamos o certificado.
    """)
    return


@app.cell
def _(interpolante):
    def estado_X(S, i):
        return S.clone(f"X{i}")

    def estado_Y(S, j):
        return S.clone(f"Y{j}")

    def igualdade_de_estados(a, b):
        return z3.And([x == y for x, y in zip(a, b)])

    def instancia_em(S, formula, estado):
        return z3.substitute(formula, *zip(S.X, estado))

    def para_variaveis_base(S, formula, estado):
        return z3.substitute(formula, *zip(estado, S.X))

    def insatisfazivel(*formulas, timeout_ms=60000):
        solver = z3.Solver()
        solver.set("timeout", timeout_ms)
        solver.add(*formulas)
        resultado = solver.check()
        if resultado == z3.unknown:
            raise RuntimeError("o solver respondeu 'unknown'")
        return resultado == z3.unsat


    def itp_mc_certificado(S, estrategia="só m", max_iteracoes=30, max_majorante=14):
        registo = []

        def nota(n, m, passo, texto):
            registo.append((n, m, passo, texto))

        def resposta(resultado, iteracoes, n, m, invariante=None):
            return {"resultado": resultado, "invariante": invariante, "par": (n, m),
                    "iteracoes": iteracoes, "registo": registo}

        def interpolante_no_topo(A, B, topo):
            estado, itp = interpolante(A, B)
            if estado != "sat":
                raise RuntimeError(f"o Spacer respondeu {estado} ao calcular um interpolante")
            return para_variaveis_base(S, itp, topo)

        # passo 1: sem estados que sejam iniciais e de erro ao mesmo tempo, não vale a pena continuar
        if not insatisfazivel(S.I, S.E):
            nota(0, 0, "1", "I ∧ E é satisfazível: inseguro")
            return resposta("unsafe", 1, 0, 0)

        n = m = 0
        alcancavel_n = S.init_at(estado_X(S, 0))     # R_n: traço de n passos a partir de I
        inseguro_m = S.error_at(estado_Y(S, 0))      # U_m: traço de m passos (para trás) a partir de E

        for iteracao in range(max_iteracoes):
            # passo 2: Q_{n,m} satisfazível => traço real de I a E com n+m transições
            A = z3.And(alcancavel_n, igualdade_de_estados(estado_X(S, n), estado_Y(S, m)))
            if not insatisfazivel(A, inseguro_m):
                nota(n, m, "2", f"Q_{n},{m} é satisfazível: traço de I a E com {n + m} transições")
                return resposta("unsafe", iteracao + 1, n, m)

            # passo 3: interpolante C(Y_m) de (A, U_m), escrito sobre as variáveis base
            C = interpolante_no_topo(A, inseguro_m, estado_Y(S, m))
            nota(n, m, "3", f"C = {C}")

            # passo 4: C é invariante de T?  C(X_n) ∧ T(X_n, X_{n+1}) ∧ ¬C(X_{n+1}) insatisfazível
            if insatisfazivel(instancia_em(S, C, estado_X(S, n)),
                              S.trans_at(estado_X(S, n), estado_X(S, n + 1)),
                              z3.Not(instancia_em(S, C, estado_X(S, n + 1)))):
                nota(n, m, "4", "C é invariante de T")
                return resposta("safe", iteracao + 1, n, m, C)
            nota(n, m, "4", "C não é invariante")

            # passo 5: rotina do majorante
            majorante = C
            for k in range(max_majorante):
                # A5 = S(X_n) ∧ T(X_n, Y_m): os sucessores de S, escritos no estado Y_m
                A5 = z3.And(instancia_em(S, majorante, estado_X(S, n)),
                            S.trans_at(estado_X(S, n), estado_Y(S, m)))
                if not insatisfazivel(A5, inseguro_m):
                    nota(n, m, f"5({k})", "majorante ∧ T ∧ U_m é satisfazível: a rotina falha")
                    break
                C_estrela = interpolante_no_topo(A5, inseguro_m, estado_Y(S, m))
                if insatisfazivel(C_estrela, z3.Not(majorante)):      # C* implica S: S é invariante
                    nota(n, m, f"5({k})", "C* implica o majorante: o majorante é invariante")
                    return resposta("safe", iteracao + 1, n, m, majorante)
                majorante = z3.simplify(z3.Or(majorante, C_estrela))
                nota(n, m, f"5({k})", f"majorante ← majorante ∨ C*,  C* = {C_estrela}")
            else:
                nota(n, m, "5", "limite de iterações do majorante")

            # passo 6: incrementa um só dos índices
            if estrategia == "só n" or (estrategia == "alternada" and iteracao % 2 == 0):
                alcancavel_n = z3.And(alcancavel_n, S.trans_at(estado_X(S, n), estado_X(S, n + 1)))
                n += 1
            else:
                inseguro_m = z3.And(inseguro_m, S.trans_at(estado_Y(S, m + 1), estado_Y(S, m)))
                m += 1

        return resposta("unknown", max_iteracoes, n, m)


    def verifica_certificado(S, majorante, n, m):
        def traco_ate(k):      # R_k: I(X_0) ∧ T(X_0,X_1) ∧ ... ∧ T(X_{k-1},X_k)
            return z3.And([S.init_at(estado_X(S, 0))] +
                          [S.trans_at(estado_X(S, i), estado_X(S, i + 1)) for i in range(k)])

        inseguro_m = z3.And([S.error_at(estado_Y(S, 0))] +
                            [S.trans_at(estado_Y(S, j + 1), estado_Y(S, j)) for j in range(m)])
        antes, depois = S.clone("P0"), S.clone("P1")
        return {
            "majorante é invariante de T": insatisfazivel(
                instancia_em(S, majorante, antes), S.trans_at(antes, depois),
                z3.Not(instancia_em(S, majorante, depois))),
            f"R_{n} implica o majorante": insatisfazivel(
                traco_ate(n), z3.Not(instancia_em(S, majorante, estado_X(S, n)))),
            f"U_{m} e o majorante são incompatíveis": insatisfazivel(
                inseguro_m, instancia_em(S, majorante, estado_Y(S, m))),
            f"sem traços de I a E com menos de {n + m} transições": all(
                insatisfazivel(traco_ate(k), S.error_at(estado_X(S, k))) for k in range(n + m)),
        }

    return (
        insatisfazivel,
        instancia_em,
        itp_mc_certificado,
        verifica_certificado,
    )


@app.cell
def _(itp_mc_certificado, tem_quantificadores):
    def sem_quantificadores(formula):
        if not tem_quantificadores(formula):       # a tática pode devolver True se não houver nenhum
            return z3.simplify(formula)
        objetivo = z3.Goal()
        objetivo.add(formula)
        return z3.simplify(z3.Tactic("qe")(objetivo).as_expr())


    def imagem_seguinte(S, estados):
        com_quantificador = z3.Exists(S.X, z3.And(estados, S.T))        # fórmula sobre X'
        sobre_seguinte = sem_quantificadores(com_quantificador)
        return z3.substitute(sobre_seguinte, *zip(S.Xp, S.X))           # renomeia X' para X


    def imagem_anterior(S, estados):
        estados_no_seguinte = z3.substitute(estados, *zip(S.X, S.Xp))
        return sem_quantificadores(z3.Exists(S.Xp, z3.And(S.T, estados_no_seguinte)))


    def completa_invariante(S, majorante, n, m):
        alcancaveis_exatos = []                  # R_0, ..., R_{n-1}
        atuais = S.I
        for k in range(n):
            alcancaveis_exatos.append(atuais)
            if k < n - 1:                        # só se calcula a imagem quando vai ser usada
                atuais = imagem_seguinte(S, atuais)

        pre_exatos = []                          # Pre_0, ..., Pre_{m-1}
        atuais = S.E
        for j in range(m):
            pre_exatos.append(atuais)
            if j < m - 1:
                atuais = imagem_anterior(S, atuais)

        parte_do_majorante = z3.And([majorante] + [z3.Not(pre) for pre in pre_exatos])
        return z3.simplify(z3.Or(alcancaveis_exatos + [parte_do_majorante]))


    def itp_mc(S, estrategia="só m", max_iteracoes=30, max_majorante=14):
        resultado = itp_mc_certificado(S, estrategia, max_iteracoes, max_majorante)
        resultado["majorante"] = resultado["invariante"]
        if resultado["resultado"] == "safe":
            n, m = resultado["par"]
            resultado["invariante"] = completa_invariante(S, resultado["majorante"], n, m)
        return resultado

    return completa_invariante, itp_mc


@app.cell
def _(anel, itp_mc, verifica_certificado):
    _sfots = anel(2)
    _r = itp_mc(_sfots, "só m")
    print("N=2 seguro:", _r["resultado"], "| par (n, m) =", _r["par"],
          "| pares examinados:", _r["iteracoes"])
    for _n, _m, _passo, _texto in _r["registo"]:
        print(f"  ({_n},{_m}) passo {_passo}: {_texto}")
    print("certificado:", verifica_certificado(_sfots, _r["majorante"], *_r["par"]))
    print("invariante completo passa o e_invariante:",
          e_invariante(_sfots, _r["invariante"])["e_invariante"])
    print()
    _v = itp_mc(anel(2, regenera=True), "só m")
    print("variante N=2:", _v["resultado"], "| par (n, m) =", _v["par"])
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    **Leitura do `itp_mc` em $N=2$.**

    - O algoritmo conclui **seguro** no par $(n,m) = (0,2)$, ao fim de 3 pares examinados. Com a estratégia `"só m"`, $n$ fica sempre em 0 ($R_0 = I$) e só se desdobra o lado do erro ($U_m$): os interpolantes são, portanto, aproximações de $I$ que não chegam ao erro em $m$ passos.
    - Em $m=0$ e $m=1$ os interpolantes ($\neg c_0$; $\neg c_0 \wedge \neg c_1$) **não são invariantes** (passo 4) e a rotina do majorante **falha** logo ao primeiro passo (o majorante ainda chega ao erro em $m$ passos).
    - Em $m=2$ o interpolante é $\neg c_1 \wedge \neg t_1$, que também não é invariante, mas desta vez a rotina do majorante **funciona**: junta duas vezes um $C^*$ ($5(0)$ e $5(1)$) e à terceira $C^*$ implica o majorante, e este é então invariante de $T$. Os $C^*$ já têm a forma "no máximo um testemunho" e "$c_i$ exclui $t_j$ ($j \neq i$)", ou seja, o algoritmo **redescobre** pedaços do invariante manual.
    - O certificado passa as 4 verificações de `verifica_certificado` e o invariante **completo** passa o `e_invariante`.
    - Na **variante** o algoritmo conclui **inseguro** em $(0,5)$: $Q_{0,5}$ é satisfazível, ou seja, há um traço com $0+5$ transições, exatamente o comprimento do traço do BMC (R4).
    """)
    return


@app.cell
def _(anel, itp_mc_certificado):
    for _n in [2, 3]:
        _sfots = anel(_n)
        for _estrategia in ["alternada", "só n", "só m"]:
            _inicio = time.perf_counter()
            _r = itp_mc_certificado(_sfots, _estrategia)
            print(f"N={_n} {_estrategia:<9}: {_r['resultado']}, par {_r['par']}, "
                  f"{_r['iteracoes']} pares examinados, {time.perf_counter() - _inicio:.2f}s")
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    **Escolha da estratégia de incremento de $(n,m)$.** O enunciado deixa a estratégia ao nosso critério, desde que seja justificada. Comparámos as três em $N=2$ e $N=3$:

    | $N$ | estratégia | resultado | par $(n,m)$ | pares examinados | tempo |
    |---|---|---|---|---|---|
    | 2 | `alternada` | safe | (2, 2) | 5 | 0,28 s |
    | 2 | `só n` | **unknown** | (30, 0) | 30 | 1,50 s |
    | 2 | `só m` | safe | (0, 2) | 3 | 0,20 s |
    | 3 | `alternada` | safe | (6, 5) | 12 | 1,93 s |
    | 3 | `só n` | **unknown** | (30, 0) | 30 | 39,5 s |
    | 3 | `só m` | safe | (0, 3) | 4 | 0,48 s |

    - **`só n` não termina dentro do limite** (esgota os 30 pares em ambos os $N$, e em $N=3$ gasta 39 s). A hipótese é que, com $m = 0$, o interpolante só tem de afastar $R_n$ do próprio $E$, e fica demasiado fraco para fechar (o majorante nunca se torna invariante).
    - **`alternada` conclui, mas o par é maior e varia** entre execuções (em $N=3$ obtivemos $(3,3)$ e $(6,5)$ em execuções diferentes), porque o caminho do Z3 muda.
    - **`só m` conclui sempre com o par mais pequeno** ($n=0$, $m = N$ em $N=2,3$), é a mais rápida e a mais estável. Com $n = 0$, $R_0 = I$ e o algoritmo parte do estado inicial e só desdobra o lado do erro.

    Por isso usamos `"só m"` (o valor por omissão de `itp_mc`) em todo o R5. Os tempos e os pares são de execuções isoladas.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## R4 (continuação) e R5 · A variante e a comparação dos três algoritmos

    ### A variante com regeneração

    A regra `regenerar` e o traço mínimo de 5 passos estão na secção R4. Aqui só interessa o comportamento dos algoritmos: **todos** têm de concluir `unsafe` nas linhas com `regenera = True` da tabela. O PDR devolve `unsat` com um caminho de locais (que `pdr_verifica` converte em 5 passos), o `itp_mc` conclui `unsafe` quando $Q_{n,m}$ é satisfazível, em $(n,m) = (0,5)$, e o Spacer responde `unsat` às cláusulas de Horn.

    ### O que se compara (R5)

    Para cada $N$ e cada algoritmo, `executa_algoritmos` regista:

    | coluna | significado |
    |---|---|
    | `veredicto` | `safe`/`unsafe`, normalizado, e comparado com a BFS |
    | `tempo (s)` | tempo de execução do algoritmo (no `itp_mc` é a **mediana de 3 execuções**, porque o caminho varia) |
    | `iterações` | PDR: nº de *frames*; `itp_mc`: nº de pares $(n,m)$ examinados; Spacer: nível máximo da pesquisa |
    | `dimensão (nós)` | nº de nós distintos da fórmula do invariante (`tamanho_formula`); no `itp_mc` é o do **majorante** |
    | `lemas` | nº de conjuntos do invariante (PDR e Spacer) |
    | `verificado` | o invariante passou no `e_invariante` (e, no PDR, também no `e_modelo`; no `itp_mc` o certificado passou no `verifica_certificado`) |
    | `detalhe` | obrigações de prova (PDR), par $(n,m)$ e custo da completação (`itp_mc`) |

    **Validação.** `valida_resultados` e `valida_tracos` juntam 79 verificações automáticas: o veredicto de cada algoritmo coincide com a BFS, cada invariante é verificado de forma independente, os algoritmos concordam entre si e o BMC dá um traço válido e mínimo (5 passos) na variante e nenhum na versão segura. A célula só mostra a tabela se **todas** passarem (`assert`).

    **Limites do que se corre.** A tabela com o interruptor desligado tem $N=2,3$ (poucos segundos até um minuto). Ativar o interruptor inclui $N=4$ com os três algoritmos (cerca de 10 minutos na primeira vez, quase todos do PDR) e $N=5$ a $8$ sem PDR, que já não é viável (ver abaixo). Cada tempo é de **uma execução** e depende da máquina; o PDR e o `itp_mc` têm variabilidade (o PDR em $N=4$ demorou entre 177 e 329 s em execuções diferentes), mas os veredictos nunca mudaram.
    """)
    return


@app.function
def tamanho_formula(formula):
    vistos = set()
    por_visitar = [formula]
    while por_visitar:
        f = por_visitar.pop()
        if f.get_id() in vistos:
            continue
        vistos.add(f.get_id())
        por_visitar.extend(f.children())
    return len(vistos)


@app.cell
def _(
    anel,
    bfs_referencia,
    bmc,
    completa_invariante,
    itp_mc_certificado,
    pdr_verifica,
    spacer_direto,
    validar_traco,
    verifica_certificado,
):
    def normaliza_veredicto(resultado):
        return {"sat": "safe", "safe": "safe", "unsat": "unsafe", "unsafe": "unsafe"}.get(resultado, "unknown")


    def executa_spacer(S):
        r = spacer_direto(S)
        registo = {"algoritmo": "Spacer", "veredicto": normaliza_veredicto(r["resultado"]),
                   "tempo": r["tempo"], "iteracoes": r["estatisticas"].get("SPACER max query lvl"),
                   "dimensao": None, "lemas": r["n_lemas"], "verificacao": None, "detalhe": ""}
        if r["invariante"] is not None:
            registo["dimensao"] = tamanho_formula(r["invariante"])
            registo["verificacao"] = e_invariante(S, r["invariante"])["e_invariante"]
        return registo


    def executa_pdr(S, max_passos=5000):
        r = pdr_verifica(S, max_passos=max_passos)
        registo = {"algoritmo": "PDR", "veredicto": normaliza_veredicto(r["resultado"]),
                   "tempo": r["tempo"], "iteracoes": r["frames"], "dimensao": None, "lemas": r["n_lemas"],
                   "verificacao": None, "detalhe": f"{r['obrigacoes']} obrigações"}
        if r["resultado"] == "sat":
            registo["dimensao"] = tamanho_formula(r["invariante_int"])
            registo["verificacao"] = bool(e_invariante(S, r["invariante"])["e_invariante"]
                                          and r["e_modelo_cfa"])
        elif r["resultado"] == "unsat":
            registo["detalhe"] += f", traço de {r['passos_traco']} passos"
        return registo


    def executa_itp(S, repeticoes=3, completar=True):
        corridas = []
        for _ in range(repeticoes):
            inicio = time.perf_counter()
            try:
                r = itp_mc_certificado(S, "só m")
            except RuntimeError as erro:
                return {"algoritmo": "itp_mc", "veredicto": "erro", "tempo": None, "iteracoes": None,
                        "dimensao": None, "lemas": None, "verificacao": None, "detalhe": str(erro)}
            r["tempo"] = time.perf_counter() - inicio
            corridas.append(r)

        veredictos = {normaliza_veredicto(r["resultado"]) for r in corridas}
        pares = [r["iteracoes"] for r in corridas]
        tempos = sorted(r["tempo"] for r in corridas)
        ultima = corridas[-1]
        registo = {"algoritmo": "itp_mc",
                   "veredicto": next(iter(veredictos)) if len(veredictos) == 1 else "inconsistente",
                   "tempo": tempos[len(tempos) // 2],                      # mediana
                   "iteracoes": str(min(pares)) if min(pares) == max(pares) else f"{min(pares)}-{max(pares)}",
                   "dimensao": None, "lemas": None, "verificacao": None,
                   "detalhe": f"par {ultima['par']}"}

        if registo["veredicto"] == "safe":
            registo["dimensao"] = tamanho_formula(ultima["invariante"])      # o majorante
            registo["verificacao"] = all(
                all(verifica_certificado(S, r["invariante"], *r["par"]).values()) for r in corridas)
            if completar:
                inicio = time.perf_counter()
                completo = completa_invariante(S, ultima["invariante"], *ultima["par"])
                tempo_completar = time.perf_counter() - inicio
                invariante_ok = e_invariante(S, completo)["e_invariante"]
                registo["detalhe"] += (f"; completar {tempo_completar:.1f}s, "
                                       f"{tamanho_formula(completo)} nós, e_invariante={invariante_ok}")
                registo["verificacao"] = registo["verificacao"] and invariante_ok
        return registo


    def executa_algoritmos(N, regenera, repeticoes_itp=3, completar_ate_N=4, incluir_pdr=True):
        S = anel(N, regenera)
        seguro_bfs = bfs_referencia(N, regenera)["seguro"]
        registos = []
        if incluir_pdr:
            registos.append(executa_pdr(S))
        registos.append(executa_itp(S, repeticoes_itp, completar=(N <= completar_ate_N)))
        registos.append(executa_spacer(S))
        for r in registos:
            r["N"], r["regenera"], r["bfs_seguro"] = N, regenera, seguro_bfs
        return registos


    def valida_resultados(registos):
        verificacoes = []
        for r in registos:
            etiqueta = f"{r['algoritmo']} N={r['N']} regenera={r['regenera']}"
            esperado = "safe" if r["bfs_seguro"] else "unsafe"
            verificacoes.append((f"{etiqueta}: veredicto coincide com a BFS", r["veredicto"] == esperado))
            if r["veredicto"] == "safe":
                verificacoes.append((f"{etiqueta}: invariante verificado de forma independente",
                                     r["verificacao"] is True))
        veredictos_por_caso = {}
        for r in registos:
            veredictos_por_caso.setdefault((r["N"], r["regenera"]), set()).add(r["veredicto"])
        for (n, regenera), veredictos in veredictos_por_caso.items():
                    verificacoes.append((f"N={n} regenera={regenera}: os algoritmos concordam",
                                 len(veredictos) == 1))
        return verificacoes


    def valida_tracos(ns=(2, 3, 4), K=8):
        verificacoes = []
        for n in ns:
            for regenera in (False, True):
                S = anel(n, regenera)
                traco = bmc(S, K)
                referencia = bfs_referencia(n, regenera)
                if referencia["seguro"]:
                    verificacoes.append((f"BMC N={n} regenera={regenera}: sem traço (a BFS diz seguro)",
                                         traco is None))
                else:
                    minimo = len(referencia["traco"]) - 1
                    ok = traco is not None and validar_traco(S, traco) and len(traco) - 1 == minimo
                    verificacoes.append((f"BMC N={n} regenera={regenera}: traço válido e mínimo ({minimo} passos)", ok))
        return verificacoes


    def mostra_verificacoes(verificacoes):
        for descricao, passou in verificacoes:
            print(("✅ " if passou else "❌ ") + descricao)
        print(f"\n{sum(passou for _, passou in verificacoes)}/{len(verificacoes)} verificações passaram")

    return (
        executa_algoritmos,
        mostra_verificacoes,
        valida_resultados,
        valida_tracos,
    )


@app.cell
def _(executa_algoritmos):
    registos_comparacao = []
    for _n in [2, 3]:
        for _regenera in [False, True]:
            registos_comparacao += executa_algoritmos(_n, _regenera)
    return (registos_comparacao,)


@app.cell
def _():
    incluir_extra_ui = mo.ui.switch(label="Incluir N = 4 a 8")
    incluir_extra_ui
    return (incluir_extra_ui,)


@app.cell
def _(executa_algoritmos, incluir_extra_ui):
    @mo.cache
    def corre_extra():
        # N=4 com os três algoritmos (PDR ≈ 5 min); N=5..8 só itp_mc e Spacer (o PDR não escala)
        registos = []
        for _regenera in [False, True]:
            registos += executa_algoritmos(4, _regenera)
        for _n in [5, 6, 7, 8]:
            for _regenera in [False, True]:
                registos += executa_algoritmos(_n, _regenera, incluir_pdr=False)
        return registos

    registos_extra = corre_extra() if incluir_extra_ui.value else []
    return (registos_extra,)


@app.cell
def _(
    mostra_verificacoes,
    registos_comparacao,
    registos_extra,
    valida_resultados,
    valida_tracos,
):
    _todos = registos_comparacao + registos_extra
    _ns = tuple(sorted({r["N"] for r in _todos}))
    _verificacoes = valida_resultados(_todos) + valida_tracos(ns=_ns)
    mostra_verificacoes(_verificacoes)
    assert all(passou for _, passou in _verificacoes)

    mo.ui.table([{"algoritmo": r["algoritmo"], "N": r["N"], "regenera": r["regenera"],
                  "veredicto": r["veredicto"],
                  "tempo (s)": None if r["tempo"] is None else round(r["tempo"], 2),
                  "iterações": str(r["iteracoes"]), "dimensão (nós)": r["dimensao"],
                  "lemas": r["lemas"], "verificado": r["verificacao"], "detalhe": r["detalhe"]}
                 for r in _todos], selection=None)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    **Resultados (uma execução; tempos em segundos; versão segura).**

    | $N$ | PDR tempo | PDR frames | PDR dim. | `itp_mc` tempo | `itp_mc` dim. (majorante) | Spacer tempo | Spacer nível | Spacer lemas | Spacer dim. |
    |---|---|---|---|---|---|---|---|---|---|
    | 2 | 4,2 | 6 | 54 | 0,20 | 15 | 0,02 | 4 | 4 | 13 |
    | 3 | 22,7 | 7 | 421 | 0,68 | 39 | 0,04 | 5 | 12 | 25 |
    | 4 | 252 | 8 | 3462 | 1,13 | 58 | 0,15 | 7 | 24 | 41 |
    | 5 | não corrido | | | 1,95 | 89 | 0,34 | 8 | 40 | 61 |
    | 6 | | | | 4,37 | 119 | 0,55 | 9 | 60 | 85 |
    | 7 | | | | 6,97 | 160 | 1,11 | 10 | 84 | 113 |
    | 8 | | | | 8,09 | 217 | 1,70 | 11 | 112 | 145 |

    **Leitura.**

    - **Todos os veredictos coincidem com a BFS**, e todos os invariantes extraídos (PDR e Spacer até $N=8$ no Spacer e $N=4$ no PDR; `itp_mc` completo até $N=4$, certificado até $N=8$) foram verificados de forma independente.
    - **PDR:** o tempo multiplica-se por cerca de 5 a 11 a cada $N$ (4,2 s, 22,7 s, 252 s), as obrigações de prova por cerca de 6 a 7 (52, 297, 2022) e o invariante tem 10, 82 e 599 lemas. O PDR **não escala**: em $N=5$ extrapolamos pelo menos 25 minutos (valor pouco fiável, por haver só três pontos), e por isso **não foi executado**.
    - **Spacer:** o mais rápido e com o invariante mais pequeno. Os lemas são exatamente $2N(N-1)$ (4, 12, 24, 40, 60, 84, 112) e a dimensão cresce de forma suave (aproximadamente quadrática). O tempo vai de 0,02 s a 1,7 s.
    - **`itp_mc`:** é cerca de 5 a 17 vezes mais lento do que o Spacer (porque o Spacer é o seu motor: cada interpolante é uma chamada ao Spacer), mas escala bem: 8 s em $N=8$. O **majorante** tem dimensão da mesma ordem que o invariante do Spacer. O que **explode** é a completação num invariante verificável: 31, 561 e 7344 nós para $N=2,3,4$ (7,8 s em $N=4$), e por isso para $N \ge 5$ ficamos com o certificado.
    - **Variante** (`regenera = True`): os três algoritmos detetam a insegurança em todos os $N$ corridos (PDR até $N=4$), com o traço de 5 passos. Deteta-se mais depressa do que se prova: o `itp_mc` leva cerca de 1 s e o Spacer cerca de 0,9 s em $N=8$.
    - **Porquê o PDR é tão mais lento:** trabalha sobre **inteiros** (a tradução dos booleanos acrescenta restrições de domínio e o MBP de LIA generaliza pior neste modelo), e o invariante que encontra é muito maior que o do Spacer (3462 contra 41 nós em $N=4$), isto é, os lemas são mais fracos do que os que o Spacer encontra com booleanos.

    ## Bónus · O invariante como reforço da $k$-indução

    `k_inducao_reforcada` prova $P \equiv \neg E \wedge \mathit{reforço}$ por $k$-indução. Com o invariante como reforço, o passo indutivo deixa de partir de estados inacessíveis, e a primeira célula mede o menor $k$ que prova a segurança para cada reforço. A segunda compara os invariantes encontrados por cada algoritmo: a entrada (linha $A$, coluna $B$) é `True` se $A \Rightarrow B$ é válido, isto é, se $A$ é mais forte que $B$ (descreve menos estados).
    """)
    return


@app.cell
def _(cadeia_de_transicoes, insatisfazivel, instancia_em):
    def k_inducao_reforcada(S, k, reforco):
        def propriedade_em(estado):
            return z3.And(z3.Not(S.error_at(estado)), instancia_em(S, reforco, estado))

        # caso base: I(X_0) ∧ T(X_0,X_1) ∧ ... ∧ T(X_{k-2},X_{k-1}) ∧ (¬P(X_0) ∨ ... ∨ ¬P(X_{k-1}))
        estados = [S.clone(f"b{i}") for i in range(k)]
        base_ok = insatisfazivel(S.init_at(estados[0]), cadeia_de_transicoes(S, estados),
                                 z3.Or([z3.Not(propriedade_em(e)) for e in estados]))

        # passo: P(X_0) ∧ ... ∧ P(X_{k-1}) ∧ T(X_0,X_1) ∧ ... ∧ T(X_{k-1},X_k) ∧ ¬P(X_k)
        estados = [S.clone(f"p{i}") for i in range(k + 1)]
        passo_ok = insatisfazivel(*[propriedade_em(e) for e in estados[:k]],
                                  cadeia_de_transicoes(S, estados),
                                  z3.Not(propriedade_em(estados[k])))
        return {"k": k, "base": base_ok, "passo": passo_ok, "provado": base_ok and passo_ok}

    return (k_inducao_reforcada,)


@app.cell
def _(anel, invariante_manual, k_inducao_reforcada, spacer_direto):
    for _n in [2, 3, 4]:
        _sfots = anel(_n)
        _reforcos = {"nenhum (só ¬E)": z3.BoolVal(True),
                     "invariante manual": invariante_manual(_sfots),
                     "invariante do Spacer": spacer_direto(_sfots)["invariante"]}
        for _nome, _reforco in _reforcos.items():
            _primeiro_k = next((k for k in range(1, 6)
                                if k_inducao_reforcada(_sfots, k, _reforco)["provado"]), None)
            print(f"N={_n} reforço {_nome:<22}: primeiro k que prova a segurança (k<=5) = {_primeiro_k}")
    return


@app.cell
def _(anel, implica, invariante_manual, itp_mc, pdr_verifica, spacer_direto):
    for _n in [2, 3]:
        _sfots = anel(_n)
        _invariantes = {"manual": invariante_manual(_sfots),
                        "Spacer": spacer_direto(_sfots)["invariante"],
                        "PDR": pdr_verifica(_sfots)["invariante"],
                        "itp_mc completo": itp_mc(_sfots, "só m")["invariante"]}
        _nomes = list(_invariantes)
        print(f"N={_n}: linha A, coluna B = (A implica B)")
        print(" " * 18 + "".join(f"{_nome:>18}" for _nome in _nomes))
        for _a in _nomes:
            print(f"{_a:<18}" + "".join(f"{str(implica(_invariantes[_a], _invariantes[_b])):>18}"
                                         for _b in _nomes))
        print()
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    **Leitura do bónus.**

    - **Reforço pela $k$-indução:** sem reforço, a $k$-indução prova $N=2$ só com $k=5$ e **não prova** $N=3,4$ até $k=5$. Com o invariante manual ou o do Spacer como reforço, prova com **$k=1$** em $N=2,3,4$: o invariante torna a propriedade **indutiva**, e a indução simples (com $k=1$) já chega. Isto confirma que o que faltava à $k$-indução era exatamente um invariante mais forte.
    - **Comparação dos invariantes** ($N=2,3$, mesmo resultado nos dois): o invariante manual **implica** o do Spacer e o do `itp_mc` completo, mas não o do PDR; o do PDR implica o do Spacer e o do `itp_mc`, mas não o manual. O do Spacer e o do `itp_mc` completo implicam-se **mutuamente** (são equivalentes nos casos testados). Conclusão: não há um único invariante. O manual é mais forte do que o do Spacer, e o do PDR é mais forte do que ele mas **incomparável com o manual**. Todos servem, porque basta cada um ser indutivo e excluir o erro.

    ## Conclusão

    Modelámos o anel com testemunho como um **SFOTS** em Z3, parametrizado por $N$ (R1), e validámo-lo contra uma enumeração independente (BFS). O BMC dá traços de erro mínimos e válidos na variante com regeneração (R4: 5 passos para todo o $N$).

    ### Resultados

    | requisito | resultado |
    |---|---|
    | **R2** $k$-indução | falha: para $N=2$ só prova com $k \ge 5$, e para $N=3,4$ não prova até $k=8$. Os contra-exemplos têm $X_0$ **inacessível** e violam "exatamente um testemunho" ou "$c_i \Rightarrow t_i$". |
    | **R3** PDR e interpolantes | provam a segurança e o invariante é verificado de forma independente (PDR até $N=4$, `itp_mc` completo até $N=4$, certificado até $N=8$, Spacer até $N=8$). |
    | **R4** variante | os três algoritmos detetam a insegurança em todos os $N$ corridos, e o BMC dá o traço de 5 passos. |
    | **R5** comparação | Spacer $\ll$ `itp_mc` $\ll$ PDR em tempo; o PDR deixa de ser viável em $N=5$. |
    | **Validação** | 79 de 79 verificações automáticas passaram. |

    ### O que aprendemos

    1. **A $k$-indução falha porque a propriedade não é indutiva.** A segurança depende de um invariante mais forte ("exatamente um testemunho" e $c_i \Rightarrow t_i$), e com ele como reforço a $k$-indução prova com $k=1$.
    2. **O Spacer com CHCs é o melhor algoritmo aqui:** tem os invariantes mais pequenos e é o mais rápido. Os seus lemas crescem como $2N(N-1)$.
    3. **O `itp_mc` dá um certificado, não um invariante.** O algoritmo do Capítulo 4 termina com $(S, n, m)$; para o `e_invariante` foi preciso **completá-lo**, e esse passo cresce depressa com $N$.
    4. **O PDR sobre inteiros paga a tradução** (booleanos $\to$ $\{0,1\}$ com restrições de domínio) e não escala para além de $N=4$.
    5. **A validação cruzada** (BFS, BMC, `e_invariante`, `e_modelo`, `verifica_certificado`) apanha erros que o solver, sozinho, nunca denunciaria.

    ### Limitações

    - Cada tempo é de **uma execução** (o `itp_mc` é a mediana de 3); o PDR e o `itp_mc` têm variabilidade entre execuções.
    - O PDR não foi executado a partir de $N=5$ (a estimativa de pelo menos 25 minutos é uma extrapolação de 3 pontos). Os invariantes completos do `itp_mc` só foram verificados até $N=4$.
    - Os resultados valem para os $N$ corridos ($N \le 8$); a segurança para $N$ arbitrário não está provada (os invariantes são por $N$, embora o manual seja claramente genérico).
    - **Limites usados em cada algoritmo.** Spacer e interpolantes: *timeout* de 60 s por chamada. PDR: no máximo 20 *frames* e 5000 obrigações de prova. `itp_mc`: no máximo 30 pares $(n,m)$ e 14 iterações da rotina do majorante, e o Z3 com *timeout* de 60 s nos testes de satisfazibilidade. Se algum limite se esgotar, o resultado é `unknown` (nunca se interpreta como `safe` ou `unsafe`). Os limites estão bem acima do necessário nos $N$ testados (o `itp_mc` parou sempre com $n+m \le 5$ e a rotina do majorante precisou de poucas iterações). A completação do invariante do `itp_mc` só se faz até $N=4$ (custo crescente).
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Declaração de Uso de LLM

    Em conformidade com as diretrizes da disciplina, declara-se a utilização do assistente Gemini como ferramenta de apoio ao desenvolvimento do trabalho.

    - **Link do Diálogo:** https://share.gemini.google/9lVCCeaGMbAX
    - **Auxílios:**
      - Explicação do enunciado e dos algoritmos (BMC, $k$-indução, PDR, interpolantes e invariantes).
      - Estruturação do notebook e das células de teste e validação.
      - Ajuda na depuração de erros do marimo e do Z3.
      - Redação dos textos explicativos do notebook.
    """)
    return


if __name__ == "__main__":
    app.run()
