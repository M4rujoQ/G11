# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.25.2"
app = marimo.App(width="medium")

with app.setup:
    import marimo as mo

@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # Exercício 2: Raiz quadrada inteira

    ```
    INPUT  n
    assume 0 <= n < B
    r, s, t = 0, 1, 1
    while s <= n:
        r, t = r + 1, t + 2
        s = s + t
    OUTPUT r
    assert r^2 <= n < (r+1)^2
    ```

    As variáveis são inteiros sem sinal de $w$ bits ($w$ par), $M = 2^w$. O estado de erro é o *overflow* na soma $s+t$, isto é, $s + t \ge M$.

    **Requisitos:** `pip install z3-solver`.
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 1. O CFA

    ### Locais

    | Local | Significado |
    |---|---|
    | $\ell_0$ | início, depois de `INPUT n` e `assume 0 <= n < B` |
    | $\ell_1$ | cabeça do ciclo (teste `s <= n`) |
    | $\ell_2$ | corpo do ciclo, depois de `r, t = r+1, t+2` e antes de `s = s + t` |
    | `stop` | saída do ciclo: `OUTPUT r` e verificação do `assert` |
    | `error` | overflow em `s + t` |

    ### Arestas (guardas e atribuições)

    | Origem | Guarda | Atribuição | Destino |
    |---|---|---|---|
    | $\ell_0$ | $n < B$ | $r,s,t := 0,1,1$ | $\ell_1$ |
    | $\ell_1$ | $s \le n$ | $r,t := r+1,\ t+2$ | $\ell_2$ |
    | $\ell_2$ | $s + t < M$ | $s := s+t$ | $\ell_1$ |
    | $\ell_2$ | $s + t \ge M$ | | `error` |
    | $\ell_1$ | $s > n$ | | `stop` |

    ```
                n<B / r,s,t:=0,1,1          s<=n / r,t:=r+1,t+2
       (l0) ---------------------------> (l1) --------------------> (l2)
                                          |  ^                       |  |
                                  s>n     |  |  s+t<M / s:=s+t      |  |  s+t>=M
                                          v  +----------------------+  v
                                        [stop]                      [error]
    ```

    Os overflows em `r+1` e `t+2` não precisam de aresta própria: se $s+t < M$ então $t \le s+t < M$ e $r < t$, por isso `r+1` e `t+2` só podem estourar se `s+t` estourar primeiro (ver o invariante abaixo, $t = 2r+1$).

    ### Transformador *weakest pre-condition* por local

    Seja $Q \equiv r^2 \le n < (r+1)^2$.

    $$
    \begin{aligned}
    \mathrm{wp}(\texttt{stop}) &= Q \\
    \mathrm{wp}(\texttt{error}) &= \bot \\
    \mathrm{wp}(\ell_2) &= (s + t < M) \;\wedge\; \mathrm{wp}(\ell_1)[s \mapsto s+t] \\
    \mathrm{wp}(\ell_1) &= \big(s \le n \to \mathrm{wp}(\ell_2)[r,t \mapsto r+1,\,t+2]\big) \;\wedge\; \big(s > n \to Q\big) \\
    \mathrm{wp}(\ell_0) &= n < B \to \mathrm{wp}(\ell_1)[r,s,t \mapsto 0,1,1]
    \end{aligned}
    $$

    $\mathrm{wp}(\ell_1)$ aparece nos dois lados da sua equação (o ciclo $\ell_1\to\ell_2\to\ell_1$), logo é um ponto fixo. Na prática procura-se um **invariante** $I(\ell_1)$ com $I \to \mathrm{wp}(\ell_1)$:

    $$I \;\equiv\; t = 2r+1 \;\wedge\; s = (r+1)^2 \;\wedge\; r^2 \le n$$

    - **Inicialização:** $r=0,\ s=1=(0+1)^2,\ t=1$.
    - **Preservação:** com $r'=r+1$, $t'=t+2=2r'+1$ e $s' = s+t' = (r+1)^2 + 2(r+1)+1 = (r+2)^2 = (r'+1)^2$. Além disso a guarda dá $(r+1)^2 = s \le n$, ou seja $r'^2 \le n$.
    - **Saída** ($s>n$): $(r+1)^2 > n$ e $r^2 \le n$, logo $Q$.

    Esta parte prova a correção parcial. A ausência de overflow depende de $B$ (secção 3).
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Sanidade: o CFA executado em Python

    Simulação direta do CFA com aritmética de $w$ bits, a testar o `assert` e a detetar o overflow. Serve de referência independente para o resto do notebook.
    """)


@app.cell
def _():
    def executa(n, w):
        """Percorre o CFA para a entrada n. Devolve ('stop', r, assert_ok) ou ('error', None, None)."""
        M = 2 ** w
        r, s, t = (0, 1, 1)  # l0 -> l1
        while s <= n:  # l1 -> l2
            r, t = (r + 1, t + 2)
            if s + t >= M:  # l2 -> error
                return ('error', None, None)
            s = s + t  # l2 -> l1
        return ('stop', r, r * r <= n < (r + 1) * (r + 1))
    for _w in (2, 4, 6, 8):
        erros = [n for n in range(2 ** _w) if executa(n, _w)[0] == 'error']
        asserts_ok = all((executa(n, _w)[2] for n in range(2 ** _w) if executa(n, _w)[0] == 'stop'))
        print(f'w={_w}: primeiro n com erro = {min(erros)}, assert sempre válido em stop: {asserts_ok}')
    return (executa,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 2. Sistemas de CHCs e o Spacer

    Cada local é um predicado; cada aresta é uma cláusula de Horn.

    ### Orientado às pós-condições (para a frente): $R_\ell$ = estados alcançáveis em $\ell$

    $$
    \begin{aligned}
    R_0(n) &\leftarrow n < B \\
    R_1(n,0,1,1) &\leftarrow R_0(n) \\
    R_2(n,r{+}1,s,t{+}2) &\leftarrow R_1(n,r,s,t) \wedge s \le n \\
    R_1(n,r,s{+}t,t) &\leftarrow R_2(n,r,s,t) \wedge s+t < M \\
    \mathit{Err} &\leftarrow R_2(n,r,s,t) \wedge s+t \ge M \\
    &\text{consulta: } \mathit{Err} \to \bot
    \end{aligned}
    $$

    ### Orientado às pré-condições (para trás): $U_\ell$ = estados de onde se alcança `error`

    $$
    \begin{aligned}
    U_2(n,r,s,t) &\leftarrow s+t \ge M \\
    U_2(n,r,s,t) &\leftarrow s+t < M \wedge U_1(n,r,s{+}t,t) \\
    U_1(n,r,s,t) &\leftarrow s \le n \wedge U_2(n,r{+}1,s,t{+}2) \\
    U_0(n) &\leftarrow n < B \wedge U_1(n,0,1,1) \\
    &\text{consulta: } U_0(n) \to \bot
    \end{aligned}
    $$

    Com $\mathit{error}\equiv\top$ e $\mathit{stop}\equiv\bot$ (como na ficha 11), `stop` não gera cláusulas. Resultado do Spacer: `unsat` = o erro é inalcançável (**seguro**), `sat` = alcançável (**inseguro**).

    Duas codificações: **BitVec** de $w$ bits (overflow nativo, detetado com `BVAddNoOverflow`) e **Int** (inteiros ilimitados, com o overflow escrito como $s+t \ge 2^w$).
    """)


@app.cell
def _():
    from z3 import (And, BitVecSort, BitVecVal, BoolSort, BoolVal, BVAddNoOverflow, Const, Consts,
                    Fixedpoint, Function, Implies, IntSort, IntVal, Ints, Not, Solver, ULE, ULT,
                    Z3Exception, ZeroExt, unsat)
    import time

    def make_ops(w, kind):
        '''Devolve (sorte, constante, <=, <, overflow-da-soma) para BitVec de w bits ou Int.'''
        assert kind in ("bv", "int")
        if kind == "bv":
            S = BitVecSort(w)
            V = lambda x: BitVecVal(x, w)
            le, lt = ULE, ULT                                   # comparações sem sinal
            ovf = lambda s, t: Not(BVAddNoOverflow(s, t, False))
        else:
            S = IntSort()
            V = IntVal
            le = lambda a, b: a <= b
            lt = lambda a, b: a < b
            ovf = lambda s, t: s + t >= 2**w
        return S, V, le, lt, ovf


    def run(w, B, kind="bv", direction="fwd", timeout=10000):
        '''Constrói o sistema de CHCs e consulta o Spacer. Devolve (resultado, segundos, fixedpoint).
        resultado: 'unsat' (seguro), 'sat' (inseguro) ou 'timeout'.'''
        assert direction in ("fwd", "bwd")
        S, V, le, lt, ovf = make_ops(w, kind)
        fp = Fixedpoint()
        fp.set(engine="spacer")
        fp.set(timeout=timeout)
        n, r, s, t = Consts("n r s t", S)
        fp.declare_var(n, r, s, t)
        pre = lt(n, V(B)) if kind == "bv" else And(n >= 0, lt(n, V(B)))

        if direction == "fwd":
            R0 = Function("R0", S, BoolSort())
            R1 = Function("R1", S, S, S, S, BoolSort())
            R2 = Function("R2", S, S, S, S, BoolSort())
            Err = Function("Err", BoolSort())
            for f in (R0, R1, R2, Err):
                fp.register_relation(f)
            fp.rule(R0(n), pre)
            fp.rule(R1(n, V(0), V(1), V(1)), R0(n))
            fp.rule(R2(n, r + 1, s, t + 2), [R1(n, r, s, t), le(s, n)])
            fp.rule(R1(n, r, s + t, t), [R2(n, r, s, t), Not(ovf(s, t))])
            fp.rule(Err(), [R2(n, r, s, t), ovf(s, t)])
            query = Err()
        else:
            U0 = Function("U0", S, BoolSort())
            U1 = Function("U1", S, S, S, S, BoolSort())
            U2 = Function("U2", S, S, S, S, BoolSort())
            for f in (U0, U1, U2):
                fp.register_relation(f)
            fp.rule(U2(n, r, s, t), ovf(s, t))
            fp.rule(U2(n, r, s, t), [Not(ovf(s, t)), U1(n, r, s + t, t)])
            fp.rule(U1(n, r, s, t), [le(s, n), U2(n, r + 1, s, t + 2)])
            fp.rule(U0(n), [pre, U1(n, V(0), V(1), V(1))])
            query = U0(n)

        t0 = time.time()
        try:
            res = str(fp.query(query))
        except Z3Exception:                      # o timeout do z3 levanta exceção
            res = "timeout"
        return res, time.time() - t0, fp

    print(run(4, 9,  "bv", "fwd")[:2])   # seguro
    print(run(4, 10, "bv", "fwd")[:2])   # inseguro
    return (
        And,
        BoolSort,
        BoolVal,
        Consts,
        Fixedpoint,
        Function,
        Implies,
        Ints,
        Not,
        Solver,
        Z3Exception,
        ZeroExt,
        make_ops,
        run,
        time,
        unsat,
    )


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Experiências: limites do Spacer

    Para cada $w$ testamos $B = B_{\max}(w)$ (seguro) e $B_{\max}(w)+1$ (inseguro), com $B_{\max}(w)=(2^{w/2}-1)^2$ (justificado na secção 3), nas duas codificações e nas duas orientações. Timeout de 10 s por consulta.
    """)


@app.cell
def _(run):
    def Bmax(w):
        return (2**(w//2) - 1)**2

    def tabela(ws, timeout=10000):
        linhas = []
        for kind in ("bv", "int"):
            for d in ("fwd", "bwd"):
                for w in ws:
                    for B in (Bmax(w), Bmax(w) + 1):
                        if kind == "bv" and B >= 2**w:
                            continue
                        res, dt, _ = run(w, B, kind, d, timeout)
                        esperado = "unsat" if B == Bmax(w) else "sat"
                        linhas.append((kind, d, w, B, res, dt, "ok" if res == esperado else ("--" if res == "timeout" else "ERRO")))
        print(f"{'tipo':<5}{'dir':<5}{'w':>3}{'B':>8}  {'resultado':<9}{'tempo(s)':>9}  esperado")
        for k, d, w, B, res, dt, ok in linhas:
            print(f"{k:<5}{d:<5}{w:>3}{B:>8}  {res:<9}{dt:>9.2f}  {ok}")
        return linhas

    linhas = tabela((2, 4, 6, 8))
    return (Bmax,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Limites encontrados

    Medições feitas (timeout de 10 s, z3 5.4.1) para $w$ maiores que o executado acima:

    | $w$ | BitVec, para a frente | BitVec, para trás | Int, para a frente | Int, para trás |
    |---|---|---|---|---|
    | 2, 4 | resolve (< 0,1 s) | resolve (< 0,2 s) | resolve (< 0,1 s) | resolve (< 0,1 s) |
    | 6 | resolve ($B_{\max}$: 7,6 s; $B_{\max}{+}1$: 0,5 s) | resolve (< 0,2 s) | resolve (< 0,2 s) | resolve (< 0,2 s) |
    | 8 | **timeout** | resolve (2 a 3 s) | resolve (2 a 3 s) | resolve (2 s) |
    | 10 | timeout | timeout | $B_{\max}$: timeout; $B_{\max}{+}1$: `sat` (8 s) | resolve (7,6 s) |
    | 12, 16, 32 | timeout | timeout | timeout | timeout |

    Observações:

    - **O tempo explode com $w$.** O número de iterações do ciclo é $\approx 2^{w/2}$ e o invariante que o Spacer precisa de descobrir tem de relacionar $s$, $r$ e $t$ de forma **não linear** ($s=(r+1)^2$). O Spacer só sintetiza invariantes em aritmética linear, por isso aproxima-o por muitas cláusulas lineares (uma por "degrau"), em número crescente com $w$. Isto é o limite estrutural, também em Int.
    - **Para a frente é pior em BitVec**: já em $w=8$ não termina, enquanto a orientação para trás resolve até $w=8$.
    - **Para trás é a melhor orientação** neste problema: é a única que resolve $w=10$ (em Int). A razão provável é que o conjunto dos estados inseguros é mais simples de descrever (só se chega a `error` com $s$ perto de $2^w$).
    - **Int é melhor que BitVec** a partir de $w=8$, porque o bit-blasting de somas e comparações de $w$ bits multiplica o tamanho do problema. Mesmo em Int, com $w \ge 12$ nenhuma configuração terminou em 10 s.
    - **Respostas `sat`** (inseguro) são normalmente mais rápidas que `unsat`: basta encontrar um contra-exemplo, enquanto para `unsat` é preciso um invariante.
    - Os resultados em todos os casos que terminaram coincidem com $B_{\max}$ (nenhum caso `ERRO` na tabela).
    - Um timeout não é uma resposta: o resultado fica indeterminado. Daí a necessidade de uma prova manual válida para todo o $w$ (secção 3).
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 3. O maior $B$ para o qual `error` é inalcançável

    ### Dedução

    Em $\ell_1$, o invariante dá $t=2r+1$ e $s=(r+1)^2$. Seja $k = r+1$ o valor **à entrada** de uma iteração (em $\ell_1$), de modo que $s=k^2$.

    - A iteração só corre se a guarda $s\le n$ vale, isto é, $k^2 \le n$.
    - Depois do corpo ($r'=r+1$, $t'=t+2=2k+1$), calcula-se $s+t' = k^2+2k+1 = (k+1)^2$.
    - Há overflow nessa iteração se e só se $(k+1)^2 \ge 2^w$.

    Logo há overflow numa iteração se e só se $k^2 \le n$ e $(k+1)^2 \ge 2^w$.

    Como $w$ é par, $2^w = (2^{w/2})^2$ e, com $k\ge 0$ inteiro, $(k+1)^2 \ge 2^w \iff k+1 \ge 2^{w/2} \iff k \ge k_0 := 2^{w/2}-1$.

    Como $k$ percorre $1,2,3,\dots$ enquanto $k^2\le n$, o ciclo chega a $k=k_0$ se e só se $k_0^2 \le n$. Portanto `error` é alcançável com a entrada $n$ se e só se $n \ge k_0^2$, e o menor $n$ com erro é $k_0^2$. Com a pré-condição $n<B$:

    $$\boxed{\;B_{\max}(w) = k_0^2 = \left(2^{w/2}-1\right)^2 = 2^w - 2^{w/2+1} + 1\;}$$

    | $w$ | $k_0$ | $B_{\max}$ |
    |---|---|---|
    | 2 | 1 | 1 |
    | 4 | 3 | 9 |
    | 6 | 7 | 49 |
    | 8 | 15 | 225 |
    | 16 | 255 | 65025 |
    | 32 | 65535 | 4294836225 |

    ### Prova: seguro para $B = B_{\max}$

    Seja $n < k_0^2$. Invariante de $\ell_1$: $I \equiv t=2r+1 \,\wedge\, s=(r+1)^2 \,\wedge\, r^2\le n \,\wedge\, s \le k_0^2$.

    1. **Inicial:** $r=0,s=1,t=1$ satisfaz as igualdades; $r^2 = 0 \le n$; $s=1\le k_0^2$ porque $k_0\ge 1$ (para $w\ge2$).
    2. **Sem overflow:** se se entra no corpo, $(r+1)^2 = s \le n < k_0^2$, logo $r+1 < k_0$, ou seja, $r+2 \le k_0$. Então $s+t' = (r+2)^2 \le k_0^2 = (2^{w/2}-1)^2 < 2^w = M$. A aresta $\ell_2\to\texttt{error}$ nunca dispara.
    3. **Preservação:** a atribuição preserva as igualdades (secção 1), $r'^2 = (r+1)^2 \le n$ pela guarda, e $s' = (r+2)^2 \le k_0^2$ pelo ponto anterior.
    4. **Saída:** como na secção 1, $I \wedge s>n \to Q$.

    Como $I$ é inicial, preservado, e exclui o overflow, `error` é inalcançável para todo $w$ par. $\blacksquare$

    ### Prova: inseguro para $B = B_{\max}+1$

    Com $B=k_0^2+1$, a entrada $n=k_0^2$ é válida. O ciclo corre com $k=1,2,\dots,k_0$ (cada $k^2 \le k_0^2 = n$). Na iteração $k=k_0$ calcula-se $s+t'=(k_0+1)^2 = 2^w \ge M$: overflow. Logo `error` é alcançável. $\blacksquare$

    Exemplo $w=4$: $n=9$: $s$ passa por $1, 4, 9$ e depois $9+7=16\ge 16$. Com $n=8$, pára em $s=9>8$ sem erro.

    ### Verificação computacional
    """)


@app.cell
def _(Bmax, executa):
    # (a) Força bruta sobre o CFA executável: menor n com erro
    for _w in (2, 4, 6, 8, 10, 12, 16):
        primeiro = next((n for n in range(2 ** _w) if executa(n, _w)[0] == 'error'))
        print(f'w={_w:>2}: menor n com erro = {primeiro:>6}   Bmax = {Bmax(_w):>6}   coincide: {primeiro == Bmax(_w)}')


@app.cell
def _(Bmax, run):
    # (b) Spacer: varrimento completo de B (bwd) e procura da fronteira unsat -> sat
    def fronteira(w, kind):
        res = [(B, run(w, B, kind, 'bwd', 20000)[0]) for B in range(1, 2 ** w)]
        maior_unsat = max((B for B, r in res if r == 'unsat'))
        menor_sat = min((B for B, r in res if r == 'sat'))
        monotono = all((r == ('unsat' if B <= maior_unsat else 'sat') for B, r in res))
        return (maior_unsat, menor_sat, monotono)
    for kind in ('bv', 'int'):
        for _w in (2, 4, 6):
            mu, ms, mono = fronteira(_w, kind)
            print(f'{kind:<4} w={_w}: maior B seguro = {mu:>3}, menor B inseguro = {ms:>3}, fórmula = {Bmax(_w):>3}, monótono: {mono}, confere: {mu == Bmax(_w) and ms == Bmax(_w) + 1}')


@app.cell
def _(And, Implies, Ints, Not, Solver, unsat):
    # (c) O invariante da prova, verificado com o z3 (em Int): inicial, preservado, sem overflow, pós-condição.
    def valido(f):
        sol = Solver()
        sol.add(Not(f))
        return sol.check() == unsat

    def verifica_invariante(w):
        m = 2 ** (w // 2)
        M = m * m
        k0 = m - 1
        B = k0 * k0
        n, r, s, t = Ints('n r s t')
        I = lambda n, r, s, t: And(t == 2 * r + 1, s == (r + 1) * (r + 1), r * r <= n, n < B, n >= 0, r >= 0, s <= k0 * k0)
        r2, t2, g = (r + 1, t + 2, s <= n)
        return {'inicial': valido(Implies(And(n >= 0, n < B), I(n, 0, 1, 1))), 'preservado': valido(Implies(And(I(n, r, s, t), g), I(n, r2, s + t2, t2))), 'sem overflow': valido(Implies(And(I(n, r, s, t), g), s + t2 < M)), 'implica assert': valido(Implies(And(I(n, r, s, t), Not(g)), And(r * r <= n, n < (r + 1) * (r + 1))))}
    for _w in (2, 4, 8, 16, 32, 64):
        print(f'w={_w:>2}:', verifica_invariante(_w))


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    **Leitura dos resultados da secção 3**

    - A força bruta sobre o CFA dá exatamente $B_{\max}(w)$ como menor entrada com erro, para $w$ até 16.
    - O varrimento do Spacer, para $w \in\{2,4,6\}$ e em BitVec e Int, mostra que a fronteira `unsat`/`sat` está em $B_{\max}$ / $B_{\max}+1$, e que é monótona (todos os $B\le B_{\max}$ são seguros e todos os maiores são inseguros).
    - O z3 confirma que o invariante usado na prova é inicial, preservado, exclui o overflow e implica o `assert`, para $w$ até 64. Para um $w$ **simbólico** o z3 não fechou a preservação (aritmética não linear), por isso a generalização a todo o $w$ assenta na prova manual acima, que só usa $r+1<k_0 \Rightarrow (r+2)^2 \le k_0^2$.
    - Em BitVec, $B_{\max}+1 \le 2^w-1$ para $w\ge 2$, por isso `V(B)` nunca é truncado nestas experiências.
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 4. Terminação

    **Objetivo:** provar que o programa termina sempre, isto é, que o ciclo $\ell_1\to\ell_2\to\ell_1$ não pode correr indefinidamente. Os locais `stop` e `error` são terminais (o overflow leva a `error`, onde a execução pára), por isso "termina" quer dizer "chega a `stop` ou a `error` ao fim de um número finito de passos".

    Foi usada uma **função de ranking** (não foi usada a metodologia dos *look-aheads*).

    ### Função de ranking

    $$f(n,r,s,t) \;=\; n - s$$

    Uma função de ranking é uma função das variáveis de estado para um conjunto bem fundado (aqui $\mathbb{N}$) que decresce estritamente em cada volta do ciclo enquanto este corre. Basta provar, para os estados **alcançáveis** em $\ell_1$:

    1. **Limitada:** se $s \le n$ (a guarda deixa entrar no corpo), então $f \ge 0$. Imediato: $f = n-s \ge 0$.
    2. **Decrescente:** numa iteração sem overflow, $f(\text{depois}) < f(\text{antes})$.

    ### Prova à mão

    Pelo invariante da secção 1, em $\ell_1$ tem-se $t = 2r+1 \ge 1$. Numa iteração o corpo faz $t' = t+2 \ge 3$ e depois $s' = s + t'$, logo

    $$f' = n - s' = n - s - t' = f - t' \le f - 3 < f.$$

    Como $f \in \mathbb{N}$ enquanto a guarda $s \le n$ vale, não pode decrescer indefinidamente: o ciclo faz no máximo $\lfloor n/3\rfloor + 1$ iterações (na verdade faz exatamente $\lfloor\sqrt n\rfloor$ quando não há overflow, porque $r=\lfloor\sqrt n\rfloor$ à saída). Se houver overflow, o programa pára em `error`, também em tempo finito. $\blacksquare$

    Esta prova **não precisa de $B$**: o programa termina para qualquer $n$ de $w$ bits. O $B$ só decide se termina em `stop` ou em `error`.

    Em BitVec, a aresta $\ell_2\to\ell_1$ só existe sem overflow ($s+t<M$), e é essa condição que garante $s' = s+t' > s$ (sem ela, $s$ podia dar a volta e o ranking não decrescia).

    ### Ranking codificado em CHCs

    Usa-se o sistema de acessibilidade da secção 2 (sem a aresta de erro) e acrescentam-se duas **consultas**, uma por cada condição. Cada consulta descreve uma violação, e `unsat` quer dizer que a condição vale:

    $$
    \begin{aligned}
    \mathit{Bad} &\leftarrow R_1(n,r,s,t) \wedge s \le n \wedge f(n,s) < 0 && \text{(limitada)}\\
    \mathit{Bad} &\leftarrow R_2(n,r,s,t) \wedge s+t < M \wedge f(n,s{+}t) \ge f(n,s) && \text{(decrescente)}
    \end{aligned}
    $$

    Em $R_2(n,r,s,t)$ o $s$ ainda é o valor antigo e o $t$ já é o novo $t'$, por isso o valor seguinte de $s$ é $s+t$. O Spacer tem de descobrir sozinho o invariante necessário ($t \ge 3$ em $R_2$). Em BitVec a função de ranking é calculada em $w+2$ bits (com `ZeroExt`) e comparada com sinal, para que $n-s$ nunca dê a volta.
    """)


@app.cell
def _(
    And,
    BoolSort,
    BoolVal,
    Consts,
    Fixedpoint,
    Function,
    Not,
    Z3Exception,
    ZeroExt,
    make_ops,
    time,
):
    def termina(w, B=None, kind="bv", timeout=20000, rank="n-s"):
        '''Prova de terminação por função de ranking, codificada em CHCs (Spacer).
        B=None: sem restrição sobre n (todo o n de w bits).
        rank: 'n-s' (a função correta) ou 's' (função errada, usada como controlo negativo).
        Devolve {'limitada': (res, seg), 'decrescente': (res, seg)}; 'unsat' = condição vale.'''
        S, V, le, lt, ovf = make_ops(w, kind)
        if kind == "bv":
            ext = lambda x: ZeroExt(2, x)
            f = (lambda n, s: ext(n) - ext(s)) if rank == "n-s" else (lambda n, s: ext(s))
            neg = lambda x: x < 0                    # com sinal, em w+2 bits
        else:
            f = (lambda n, s: n - s) if rank == "n-s" else (lambda n, s: s)
            neg = lambda x: x < 0
        out = {}
        for nome in ("limitada", "decrescente"):
            fp = Fixedpoint()
            fp.set(engine="spacer")
            fp.set(timeout=timeout)
            n, r, s, t = Consts("n r s t", S)
            fp.declare_var(n, r, s, t)
            R0 = Function("R0", S, BoolSort())
            R1 = Function("R1", S, S, S, S, BoolSort())
            R2 = Function("R2", S, S, S, S, BoolSort())
            Bad = Function("Bad", BoolSort())
            for g in (R0, R1, R2, Bad):
                fp.register_relation(g)
            if B is None:
                pre = BoolVal(True) if kind == "bv" else (n >= 0)
            else:
                pre = lt(n, V(B)) if kind == "bv" else And(n >= 0, lt(n, V(B)))
            fp.rule(R0(n), pre)
            fp.rule(R1(n, V(0), V(1), V(1)), R0(n))
            fp.rule(R2(n, r + 1, s, t + 2), [R1(n, r, s, t), le(s, n)])
            fp.rule(R1(n, r, s + t, t), [R2(n, r, s, t), Not(ovf(s, t))])
            if nome == "limitada":
                fp.rule(Bad(), [R1(n, r, s, t), le(s, n), neg(f(n, s))])
            else:
                fp.rule(Bad(), [R2(n, r, s, t), Not(ovf(s, t)), neg(f(n, s) - f(n, s + t) - 1)])
            t0 = time.time()
            try:
                res = str(fp.query(Bad()))
            except Z3Exception:
                res = "timeout"
            out[nome] = (res, time.time() - t0)
        return out

    # Controlo negativo: com o ranking errado f = s (que CRESCE) a condição 'decrescente' tem de falhar (sat).
    print("controlo (ranking errado f=s), Int w=8:", termina(8, None, "int", rank="s"))
    print("controlo (ranking errado f=s), BV  w=8:", termina(8, None, "bv",  rank="s"))
    return (termina,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Resultados

    Para cada $w$, testa-se com **todo o $n$** (`B=None`) e com $B=B_{\max}(w)$, em Int e em BitVec. Esperado: `unsat` nas duas consultas.
    """)


@app.cell
def _(Bmax, termina):
    def tabela_term(ws, timeout=15000):
        print(f"{'tipo':<5}{'w':>3}  {'B':>11}  {'limitada':<14}{'decrescente':<18}")
        todas_ok = True
        for kind in ("int", "bv"):
            for w in ws:
                for B in (None, Bmax(w)):
                    o = termina(w, B, kind, timeout)
                    (r1, t1), (r2, t2) = o["limitada"], o["decrescente"]
                    ok = (r1 == "unsat" and r2 == "unsat")
                    todas_ok &= ok
                    print(f"{kind:<5}{w:>3}  {str(B) if B is not None else 'todo n':>11}  "
                          f"{r1+f' ({t1:.2f}s)':<14}{r2+f' ({t2:.2f}s)':<18}{'ok' if ok else '--'}")
        return todas_ok

    todas_ok = tabela_term((2, 4, 6, 8, 12, 16))
    print("\nTerminação provada em todos os casos:", todas_ok)


@app.cell
def _():
    # Confirmação independente sobre o CFA executável: contar as iterações do ciclo.
    from math import isqrt

    def iteracoes(n, w):
        M = 2 ** w
        r, s, t, it = (0, 1, 1, 0)
        while s <= n:
            r, t = (r + 1, t + 2)
            it += 1
            if s + t >= M:
                return (it, 'error')
            s = s + t
        return (it, 'stop')
    for _w in (2, 4, 6, 8, 10, 12):
        ok = True
        max_it = 0
        for n in range(2 ** _w):
            it, fim = iteracoes(n, _w)
            max_it = max(max_it, it)
            if fim == 'stop':
                ok &= it == isqrt(n)
            ok &= it <= n // 3 + 1  # exatamente floor(sqrt(n)) iterações
        print(f'w={_w:>2}: máximo de iterações = {max_it:>3} (2^(w/2) = {2 ** (_w // 2):>3}); iterações = isqrt(n) em stop e <= n/3+1 sempre: {ok}')  # limite da prova (n - s decresce >= 3 por volta)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Limites e conclusões da secção 4

    - Em **Int**, o Spacer prova as duas condições de imediato (no máximo décimas de segundo na tabela acima, $w\le 16$; numa execução à parte também resolveu $w=32$ em milésimas): o ranking $n-s$ e o invariante $t\ge 3$ são lineares, ao contrário do invariante $s=(r+1)^2$ da segurança.
    - Em **BitVec**, resolve até $w=16$ em cerca de 1,5 s no máximo; a condição "decrescente" é a mais cara (a soma $s+t$ de $w$ bits e a comparação em $w+2$ bits entram no bit-blasting) e o tempo cresce com $w$. Numa execução à parte com $w=32$ essa consulta deu **timeout** (15 a 20 s), enquanto a condição "limitada" resolveu em menos de 0,1 s. Isto é um limite do solver, não da prova: a prova à mão vale para todo o $w$.
    - O **controlo negativo** (ranking errado $f=s$) dá `sat` na condição "decrescente", logo as respostas `unsat` não são vazias.
    - A terminação é **muito mais fácil de provar** que a segurança: não precisa do $B$, porque o ranking só depende de $s$ crescer a cada volta, e o Spacer encontra o invariante linear sozinho.
    - A confirmação por simulação mostra que o ciclo faz exatamente $\lfloor\sqrt n\rfloor$ iterações em `stop` e nunca mais de $n/3+1$.

    **Resumo do exercício:** o CFA tem cinco locais; o maior $B$ seguro é $(2^{w/2}-1)^2$ (provado à mão para todo $w$ par e confirmado computacionalmente); o Spacer resolve a segurança até $w=6$ (BitVec, para a frente), $w=8$ (BitVec, para trás, e Int) e $w=10$ (Int, para trás); e o programa termina sempre, com ranking $n-s$.
    """)

@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Link LLM: https://claude.ai/share/e7c5f597-c5e3-44fa-ad51-2b731a05d5b9
    """)
    return

if __name__ == "__main__":
    app.run()
