# 直交2軸区間束縛依存型理論 $\mathbf{V}^\Pi_{\mathrm{LN}}$ と Locally Nameless モード理論 $\mathcal{M}_{\mathbb{D} \times \mathbb{N}}$

佐藤雅彦・中野圭介「$\lambda$ 計算の代数と幾何」（TPP 2024）に基づく de Bruijn level 版の区間束縛依存型理論 $\mathbf{V}^\Pi + \mathcal{M}_{\mathbb{D}}$（`modal_dependent_v_type_theory.md`）と，その双対である de Bruijn index 版 $\mathbf{V}^\Pi_{\mathrm{idx}} + \mathcal{M}_{\mathbb{N}}$（`modal_dependent_v_index_type_theory.md`）を**直交する2軸として統合**した自己完結的な理論仕様書である．外側の自由パラメータを順序付き $\mathbb{Z}$-torsor $\mathbb{D}$（level 軸），内側の局所束縛変数を始点ラベルなしの自然数 $\mathbb{N}$（index 軸）に分離することで，`abs` なし・$\alpha$ 同値なし・独立の $(\xi)$ 規則なしの設計を保ったまま，Locally Nameless 表現の「外付け `locally closed (lc)` 述語」と「束縛ごとの `open`/`close` 往復走査」をともに解消する．

## 1. 理論の背景と直交2軸統合の全体像

単一座標系の体系には，互いに裏返しのトレードオフが存在する．
* **Level 単体（$\mathbf{V}^\Pi + \mathcal{M}_{\mathbb{D}}$）**：束縛を潜っても外側の自由変数の座標が変動しない一方，各ノードが始点ラベル $i \in \mathbb{D}$ をもち，閉じた部分木（コンビネータ）であっても配置深さごとに内部座標が変わる．
* **Index 単体（$\mathbf{V}^\Pi_{\mathrm{idx}} + \mathcal{M}_{\mathbb{N}}$）**：始点ラベルが不要で閉じた部分木が全深さで同一の構文木になる一方，束縛を潜るたびに外側の自由変数を含む型や項を毎回シフトしなければならない．

一方，従来の名前なしハイブリッド手法である **Locally Nameless 表現**（Aydemir et al., POPL 2008）は自由変数と束縛変数を分離するものの，① 未束縛のダングリング index を除外するための外付け述語 `locally closed (lc)` を全定理で引き回す必要があり，② `abs` の下を型検査・簡約するたびに index を自由変数へ置換する `open` と戻す `close` の木走査が発生するという2つの欠点をもっていた．

本体系 **$\mathbf{V}^\Pi_{\mathrm{LN}} + \mathcal{M}_{\mathbb{D} \times \mathbb{N}}$** は，先頭テレスコープ保持構文と直積モード理論 $\mathcal{M}_{\mathbb{D} \times \mathbb{N}} := \mathcal{M}_{\mathbb{D}} \times \mathcal{M}_{\mathbb{N}}$ によってこれらを一挙に解決し，以下の特徴をもつ．

1. **両軸のシフト消滅（自由パラメータ不変 ＋ 閉部分木不変）**：構文ノードは始点ラベルを一切持たず，局所束縛変数 `${}^\Phi \mathsf{b}(y)$`（$y \in \mathbb{N}$）と自由パラメータ `${}^\Phi \mathsf{f}(x)$`（$x \in \mathbb{D}$）を区別する．自由パラメータを含まない式はどの深さでも同一構文木となり，同時に自由パラメータ $\mathsf{f}(x)$ はどれだけ束縛を潜っても座標が不変に保たれる．
2. **`open`/`close` 走査なしの直接型付けと $(\beta)$ 簡約**：判断を2軸環境 $(\Gamma \mid \Delta) \vdash_{(i, n)} M : T$ 上で定式化するため，先頭テレスコープ $\Phi$ は `open` 走査なしに直接 index 環境 $\Delta$ へ積まれ，$(\beta)$ 簡約もその場で完結する．さらに自由パラメータの型参照 `lookup_lvl` も自由パラメータへの代入 `sub_lvl` も**シフト完全ゼロ**となる．
3. **Locally Closed 境界における $(\eta)$ 引き上げの自動消滅**：局所閉環境（$n = 0$，すなわち $\Delta = \cdot$）上の関数 $M_0 : \Pi^{(A)} B$ は未束縛 index を持たないため $M_0^{\uparrow 1}_0 \equiv M_0$ が成り立ち，依存 $(\eta)$ 等式が引き上げ走査すら伴わない `${}^{(A)}(M_0\ {}^{()} \mathsf{b}(0)) = M_0$` へと簡約される．
4. **4モード格子による `lc` 述語のモダリティ化と2段階 $O(1)$ シール**：直積2-圏 $\mathcal{M}_{\mathbb{D} \times \mathbb{N}}$ は「完全大域 $\mathbf{g}$・局所閉パラメータ $\mathbf{l}$・束縛テンプレート $\mathbf{b}$・2軸統合 $\mathbf{m}$」の4モード格子をなし，Locally Nameless の `lc` 条件がコモナド **$\Box_{\mathrm{idx}}$** そのものとして型に吸収される．内層構文では局所閉シール `$\mathsf{lc}^\Phi(L)$`（index 走査を $O(1)$ スキップ）と完全閉シール `$\mathsf{unbox}^\Phi(C)$`（全走査を $O(1)$ スキップ）の2段階の最適化が型安全に共存する．

| 観点 | Level 単体（$\mathbf{V}^\Pi + \mathcal{M}_{\mathbb{D}}$） | Index 単体（$\mathbf{V}^\Pi_{\mathrm{idx}} + \mathcal{M}_{\mathbb{N}}$） | 直交2軸統合（$\mathbf{V}^\Pi_{\mathrm{LN}} + \mathcal{M}_{\mathbb{D} \times \mathbb{N}}$） |
| :--- | :--- | :--- | :--- |
| **構文ノードの始点ラベル** | あり（$i^\Phi \dots$） | なし（${}^\Phi \dots$） | **なし**（${}^\Phi \dots$） |
| **自由パラメータ参照 (`lookup_lvl`)** | $(A_x)^{[j-x]}_x$ の束縛シフトが必要 | $(A_y)^{\uparrow (y+1)}_0$ の自由シフトが必要 | **無変換 $\Gamma(x)$（シフト完全ゼロ・$O(1)$）** |
| **自由パラメータ代入 (`sub_lvl`)** | $P^{[n+|\Theta|]}_x$ のシフトが必要 | $P^{\uparrow (k+|\Theta|)}_0$ のシフトが必要 | **$\Theta' \odot P$（シフト完全ゼロ）** |
| **閉コンビネータの構造共有** | 深さごとに座標が変動（`unbox` 必須） | 素の構文木のまま全深さで同一 | **素の構文木のまま全深さで同一** |
| **開いた型の多重適用（例：$\mathrm{Endo}\ T$）** | $T$ の始点ラベルが毎回シフト | $T$ の自由 index が毎回シフト | **$T = {}^{()} \mathsf{f}(x)$ も $\mathrm{Endo}$ もシフトゼロ** |
| **モード構造** | 2モード $\{\mathbf{g}, \mathbf{d}\}$（群 $\mathsf{sh}_k, \Box$） | 2モード $\{\mathbf{g}, \mathbf{i}\}$（双巡回 $\mathsf{next}_m \dashv \mathsf{fresh}_m, \Box, \sharp$） | **4モード格子 $\{\mathbf{g}, \mathbf{l}, \mathbf{b}, \mathbf{m}\}$**（両群が完全可換に共存） |

## 2. 直交2軸の座標空間 $\mathbb{D} \times \mathbb{N}$

### 2.1 アフィン自由パラメータ軸 $\mathbb{D}$ と局所スタック軸 $\mathbb{N}$

本体系のスコープ状態は，直積半順序 $(\mathbb{D}, \le) \times (\mathbb{N}, \le)$ の点 $(i, n)$ によって添字づけられる．

1. **自由パラメータ軸 $\mathbb{D}$（順序付き $\mathbb{Z}$-torsor）**：
   加法群 $(\mathbb{Z}, +, 0)$ が自由かつ推移的に作用する原点なしの離散アフィン直線であり，平行移動 $i + k \in \mathbb{D}$（$k \in \mathbb{Z}$），相対差 $j - i \in \mathbb{Z}$，および順序 $x < y \iff 0 < (y - x)$ のみを公開演算にもつ．座標 $i \in \mathbb{D}$ は「現在宣言されている自由パラメータの上限境界（利用可能な自由パラメータはすべて $x < i$）」を表す．
2. **局所束縛スタック軸 $\mathbb{N}$（始対象 $0$ つきの自然数半順序）**：
   非負整数 $n \in \mathbb{N}$ は「現在開いている未束縛の局所 de Bruijn index 枠の個数（利用可能な局所変数は $y \in [n] = \{0, \dots, n-1\}$）」を表す．切り捨て減算を $n \stackrel{.}{-} m := \max(0, n - m)$ で定める．特に **$n = 0$（$[0] = \emptyset$）は未束縛 index が皆無である Locally Closed（局所閉）状態**を表す特権的な始対象である．

直積半順序 $(i_1, n_1) \le (i_2, n_2) \iff (i_1 \le i_2 \text{ かつ } n_1 \le n_2)$ は空でなく**有向（filtered）**であり，任意の2状態 $(i_1, n_1), (i_2, n_2)$ に対して上界 $(\max(i_1, i_2),\ \max(n_1, n_2))$ が存在する．

### 2.2 直交分離による対称性と不変性

$\mathbb{D}$ と $\mathbb{N}$ はいずれも fibrant 宇宙 $\mathcal{U}_\ell$ に属さない外層インデックス・ソートである．
* $\mathbb{D}$ に特権的原点がないため，自由パラメータ座標に関する平行移動同変性（自由パラメータの $\alpha$ 不変性）が強制される．
* $\mathbb{N}$ の要素（`bvar` の番号）は各束縛ノードからの相対距離としてのみ意味をもち，$\mathbb{D}$ の平行移動作用から完全に独立している．このため，両軸の変換演算は構文上で文字通り可換となる．

## 3. 2軸統合構文空間 $\Lambda^\Pi_{\mathrm{LN}}$ と基本代数演算

### 3.1 補助構文空間 $\Lambda^\Pi_{\mathrm{LN}}$

項・型・高階型族を単一の構文空間 $\Lambda^\Pi_{\mathrm{LN}}$ に統合し，始点ラベルを一切持たない以下の5規則で帰納的に定義する．ここで $\Phi, \Psi \in (\Lambda^\Pi_{\mathrm{LN}})^*$ は式の有限列（空列 $()$，先頭追加 $A\Phi$，連接 $\Phi \cdot \Psi$，長さ $|\Phi| \in \mathbb{N}$）である．

$$
\frac{\Phi : (\Lambda^\Pi_{\mathrm{LN}})^* \quad y : \mathbb{N}}{{}^\Phi \mathsf{b}(y) : \Lambda^\Pi_{\mathrm{LN}}} \text{ bvar} \qquad
\frac{\Phi : (\Lambda^\Pi_{\mathrm{LN}})^* \quad x : \mathbb{D}}{{}^\Phi \mathsf{f}(x) : \Lambda^\Pi_{\mathrm{LN}}} \text{ fvar} \qquad
\frac{\Phi : (\Lambda^\Pi_{\mathrm{LN}})^* \quad M : \Lambda^\Pi_{\mathrm{LN}} \quad P : \Lambda^\Pi_{\mathrm{LN}}}{{}^\Phi(M\ P) : \Lambda^\Pi_{\mathrm{LN}}} \text{ app}
$$

$$
\frac{\Phi : (\Lambda^\Pi_{\mathrm{LN}})^* \quad t : \mathbb{N}}{{}^\Phi \underline{\omega \cdot t} : \Lambda^\Pi_{\mathrm{LN}}} \text{ lvl} \qquad
\frac{\Phi : (\Lambda^\Pi_{\mathrm{LN}})^* \quad \mathrm{op} \in \{(-)^+, \mathcal{U}, \mathsf{Level}{<}\} \quad K : \Lambda^\Pi_{\mathrm{LN}}}{{}^\Phi \mathrm{op}(K) : \Lambda^\Pi_{\mathrm{LN}}} \text{ uop} \qquad
\frac{\Phi : (\Lambda^\Pi_{\mathrm{LN}})^* \quad \Psi : (\Lambda^\Pi_{\mathrm{LN}})^* \quad B : \Lambda^\Pi_{\mathrm{LN}}}{{}^\Phi(\Pi^\Psi B) : \Lambda^\Pi_{\mathrm{LN}}} \text{ pi}
$$
（極限階層 $t \in \mathbb{N}$ に対し $\underline{0} := \underline{\omega \cdot 0}$・$\underline{\omega} := \underline{\omega \cdot 1}$、後者反復で $\underline{\omega \cdot t + n} := (\cdots (\underline{\omega \cdot t})^+ \cdots)^+$、具体宇宙は ${}^\Phi \mathcal{U}_n := {}^\Phi \mathcal{U}(\underline{n})$ の略記とする。`lvl` および `uop` はいずれも追加の簡約規則を持たない値構成子であり、2 段階シールは単一のモード付き構成子 `TSeal (m : seal_mode)` で統一される。）

すべての式 $M : \Lambda^\Pi_{\mathrm{LN}}$ に対し，先頭の束縛テレスコープを $\overline{M} := \Phi$，その長さを $|M| := |\Phi| \in \mathbb{N}$ と定める．先頭テレスコープ $\Phi$ および $\Pi$ のドメイン列 $\Psi$ が導入する束縛変数は**すべて局所 index 軸（`bvar`）によって参照され**，外側の自由パラメータ環境を参照するときにのみ `fvar` が用いられる．

### 3.2 連結演算 $\odot$ と正規化 $\Pi$ 作用

テレスコープ $\Phi \in (\Lambda^\Pi_{\mathrm{LN}})^*$ と式 $M : \Lambda^\Pi_{\mathrm{LN}}$ に対する**連結演算** $\Phi \odot M$，および空ドメイン消去と入れ子純粋 $\Pi$ 型の平坦化を行う**正規化 $\Pi$ 構成子** $\mathrm{mk\_pi}(\Phi, \Psi, B)$・**左 $\Pi$ 作用** $\Pi^\Psi B$ を以下で定義する．

$$
\begin{align*}
\Phi \odot ({}^\Psi \mathsf{b}(y)) &:= {}^{\Phi \cdot \Psi} \mathsf{b}(y) &
\Phi \odot ({}^\Psi \mathsf{f}(x)) &:= {}^{\Phi \cdot \Psi} \mathsf{f}(x) &
\Phi \odot ({}^\Psi(N\ P)) &:= {}^{\Phi \cdot \Psi}(N\ P) \\
\Phi \odot ({}^\Psi \underline{b}) &:= {}^{\Phi \cdot \Psi} \underline{b} &
\Phi \odot ({}^\Psi \mathrm{op}(K)) &:= {}^{\Phi \cdot \Psi} \mathrm{op}(K) &
\Phi \odot ({}^\Psi(\Pi^\Xi B)) &:= {}^{\Phi \cdot \Psi}(\Pi^\Xi B)
\end{align*}
$$

$$
\mathrm{mk\_pi}(\Phi, \Psi, B) := \begin{cases}
\Phi \odot B & (\Psi = () \text{ のとき}) \\
{}^\Phi(\Pi^{\Psi \cdot \Xi} C) & (\Psi \neq () \text{ かつ } B = {}^{()}(\Pi^\Xi C) \text{ のとき}) \\
{}^\Phi(\Pi^\Psi B) & (\text{それ以外のとき})
\end{cases}, \qquad
\Pi^\Psi B := \mathrm{mk\_pi}((), \Psi, B)
$$

始点ラベルが存在しないため，任意の $\Phi_1, \Phi_2, \Psi_1, \Psi_2, B$ に対して**付帯条件なしに**以下のモノイド作用則が構文等号（$\equiv$）として厳密に成り立つ．

$$
() \odot B \equiv B, \qquad
\Phi_1 \odot \mathrm{mk\_pi}(\Phi_2, \Psi, B) \equiv \mathrm{mk\_pi}(\Phi_1 \cdot \Phi_2, \Psi, B), \qquad
\Pi^{\Psi_1 \cdot \Psi_2} B \equiv \Pi^{\Psi_1}\big(\Pi^{\Psi_2} B\big)
$$

### 3.3 直交するシフト・引き上げ演算と厳密可換則

Index 軸の引き上げは `bvar` のみに，Level 軸のシフトと引き上げは `fvar` のみに作用する．

1. **Index 引き上げ（局所弱化）$M^{\uparrow m}_c$**（$m, c \in \mathbb{N}$）：
   $()^{\uparrow m}_c := ()$，$(A\Theta')^{\uparrow m}_c := (A^{\uparrow m}_c)(\Theta'^{\uparrow m}_{c+1})$ とし，$\Theta' := \Theta^{\uparrow m}_c$ とおくと，
   $$({}^\Theta \mathsf{b}(y))^{\uparrow m}_c := \begin{cases} {}^{\Theta'} \mathsf{b}(y) & (y < c + |\Theta|) \\ {}^{\Theta'} \mathsf{b}(y + m) & (y \ge c + |\Theta|) \end{cases}, \qquad ({}^\Theta \mathsf{f}(x))^{\uparrow m}_c := {}^{\Theta'} \mathsf{f}(x)$$
   $$({}^\Theta(P\ Q))^{\uparrow m}_c := {}^{\Theta'}(P^{\uparrow m}_{c+|\Theta|}\ Q^{\uparrow m}_{c+|\Theta|}), \quad ({}^\Theta \underline{b})^{\uparrow m}_c := {}^{\Theta'} \underline{b}, \quad ({}^\Theta \mathrm{op}(K))^{\uparrow m}_c := {}^{\Theta'} \mathrm{op}(K^{\uparrow m}_{c+|\Theta|}), \quad ({}^\Theta(\Pi^\Psi B))^{\uparrow m}_c := {}^{\Theta'}(\Pi^{\Psi^{\uparrow m}_{c+|\Theta|}}\ B^{\uparrow m}_{c+|\Theta|+|\Psi|})$$
2. **Level 右シフト作用 $M^k$**（$k \in \mathbb{Z}$）：テレスコープには要素ごとに $\Phi^k$ を適用し，
   $$({}^\Phi \mathsf{b}(y))^k := {}^{\Phi^k} \mathsf{b}(y), \quad ({}^\Phi \mathsf{f}(x))^k := {}^{\Phi^k} \mathsf{f}(x + k), \quad ({}^\Phi(N\ P))^k := {}^{\Phi^k}(N^k\ P^k), \quad ({}^\Phi \underline{b})^k := {}^{\Phi^k} \underline{b}, \quad ({}^\Phi \mathrm{op}(K))^k := {}^{\Phi^k} \mathrm{op}(K^k), \quad ({}^\Phi(\Pi^\Psi B))^k := {}^{\Phi^k}(\Pi^{\Psi^k} B^k)$$
3. **Level 引き上げ（途中パラメータ挿入）$M^{[r]}_x$**（$r \in \mathbb{N},\ x \in \mathbb{D}$）：テレスコープにも同じ閾値 $x$ のまま要素ごとに $\Theta^{[r]}_x$ を適用し，$\tilde{\Theta} := \Theta^{[r]}_x$ とおくと，
   $$({}^\Theta \mathsf{b}(y))^{[r]}_x := {}^{\tilde{\Theta}} \mathsf{b}(y), \qquad ({}^\Theta \mathsf{f}(z))^{[r]}_x := \begin{cases} {}^{\tilde{\Theta}} \mathsf{f}(z) & (z < x) \\ {}^{\tilde{\Theta}} \mathsf{f}(z + r) & (x \le z) \end{cases}$$
   であり，`app`・`lvl`・`uop`・`pi` に対しても閾値 $x$ を変えずに全部分式へ再帰する．

**基本不変性と直交可換則**：
* **直交可換性**：任意の式 $M$ に対し，$(M^{\uparrow m}_c)^k \equiv (M^k)^{\uparrow m}_c$ および $(M^{\uparrow m}_c)^{[r]}_x \equiv (M^{[r]}_x)^{\uparrow m}_c$ が無条件に成り立つ．
* **Locally Closed 不変性**：未束縛 index の個数が $n$ 未満の式（特に $n = 0$ の局所閉式 $L$）に対し，$c \ge n$ ならば $L^{\uparrow m}_c \equiv L$（特に $n = 0$ なら任意の $m, c \in \mathbb{N}$ で **$L^{\uparrow m}_c \equiv L$**）が成り立つ．
* **Parameter-Free / 右端拡張不変性**：`fvar` を含まない式 $B$ に対し $B^k \equiv B$ かつ $B^{[r]}_x \equiv B$ が成り立つ．またすべての自由パラメータが $< i$ である式 $M$ に対し，右端境界 $i$ での引き上げは **$M^{[r]}_i \equiv M$** と恒等になる．

### 3.4 2軸の依存代入・二項適用 $@$・軸間同型ブリッジ `open`/`close`

1. **Index 代入 $\mathrm{sub\_idx}(P, k, Q)$ と二項適用 $M @ P$**（$k \in \mathbb{N}$）：
   $\mathrm{sub\_idx\_tele}(P, k, ()) := ()$，$\mathrm{sub\_idx\_tele}(P, k, A\Phi') := \mathrm{sub\_idx}(P, k, A)\,\mathrm{sub\_idx\_tele}(P, k+1, \Phi')$ とし，$\Theta' := \mathrm{sub\_idx\_tele}(P, k, \Theta)$ とおく．`fvar` はそのまま通過し，`bvar` のみが置換される．
   $$\mathrm{sub\_idx}(P, k, {}^\Theta \mathsf{b}(y)) := \begin{cases}
   {}^{\Theta'} \mathsf{b}(y) & (y < k + |\Theta|) \\
   \Theta' \odot P^{\uparrow (k + |\Theta|)}_0 & (y = k + |\Theta|) \\
   {}^{\Theta'} \mathsf{b}(y - 1) & (y > k + |\Theta|)
   \end{cases}, \qquad
   \mathrm{sub\_idx}(P, k, {}^\Theta \mathsf{f}(x)) := {}^{\Theta'} \mathsf{f}(x)$$
   $$\begin{aligned}
   \mathrm{sub\_idx}(P, k, {}^\Theta(M\ N)) &:= {}^{\Theta'}\big(\mathrm{sub\_idx}(P, k + |\Theta|, M)\ \mathrm{sub\_idx}(P, k + |\Theta|, N)\big) \\
   \mathrm{sub\_idx}(P, k, {}^\Theta \underline{b}) &:= {}^{\Theta'} \underline{b}, \qquad
   \mathrm{sub\_idx}(P, k, {}^\Theta \mathrm{op}(K)) := {}^{\Theta'} \mathrm{op}(\mathrm{sub\_idx}(P, k + |\Theta|, K)) \\
   \mathrm{sub\_idx}(P, k, {}^\Theta(\Pi^\Psi B)) &:= \mathrm{mk\_pi}\big(\Theta',\ \mathrm{sub\_idx\_tele}(P, k + |\Theta|, \Psi),\ \mathrm{sub\_idx}(P, k + |\Theta| + |\Psi|, B)\big)
   \end{aligned}$$
   特に**代入される引数 $P$ が Locally Closed（$n = 0$）であるとき，$P^{\uparrow (k + |\Theta|)}_0 \equiv P$ となるため代入時の引数引き上げ走査は一切発生しない**．$|M| > 0$（$\overline{M} = A\Psi$）に対する二項関数適用 $M @ P$ は，5種すべてのノードに対して $({}^{A\Psi} \text{head}) @ P := \mathrm{sub\_idx}(P, 0, {}^\Psi \text{head})$ で一様に定義される．

2. **シフト完全ゼロの Level 代入 $\mathrm{sub\_lvl}(P, x, Q)$**（$x \in \mathbb{D}$，$P$ は自由パラメータ $< x$ のみの Locally Closed 式）：
   $P$ は未束縛 `bvar` を持たず（$P^{\uparrow m}_0 \equiv P$），自由パラメータもすべて $< x$（$P^{[r]}_x \equiv P$）であるため，**深さオフセットを一切追跡することなく，どの束縛深さにおいてもシフトなしの直接連結 $\Theta^\star \odot P$ で代入が完結する**．テレスコープには要素ごとの単純マップ $\Theta^\star := \mathrm{map}(\mathrm{sub\_lvl}(P, x, -), \Theta)$ を適用し，
   $$\mathrm{sub\_lvl}(P, x, {}^\Theta \mathsf{b}(y)) := {}^{\Theta^\star} \mathsf{b}(y), \qquad
   \mathrm{sub\_lvl}(P, x, {}^\Theta \mathsf{f}(z)) := \begin{cases}
   {}^{\Theta^\star} \mathsf{f}(z) & (z < x) \\
   \Theta^\star \odot P & (z = x) \\
   {}^{\Theta^\star} \mathsf{f}(z - 1) & (z > x)
   \end{cases}$$
   とし，`app`・`lvl`・`uop` は単純再帰，`pi` は $\mathrm{mk\_pi}(\Theta^\star, \Psi^\star, \mathrm{sub\_lvl}(P, x, B))$ で定義する．

3. **軸間同型ブリッジ `open` と `close`**：
   Index 束縛1段を新しい自由パラメータ $\mathsf{f}(i)$ として開く操作 $\mathrm{open}(i, R)$ は，独立のプリミティブではなく既存の $\mathrm{sub\_idx}$ の特殊ケースそのものである．逆の抽象化 $\mathrm{close}(i, k, Q)$ と合わせ，以下で定まる．
   $$\mathrm{open}(i, R) := \mathrm{sub\_idx}\big({}^{()} \mathsf{f}(i),\; 0,\; R\big)$$
   $$\mathrm{close}(i, k, {}^\Theta \mathsf{f}(z)) := \begin{cases} {}^{\Theta'} \mathsf{b}(k + |\Theta|) & (z = i) \\ {}^{\Theta'} \mathsf{f}(z) & (z \neq i) \end{cases}, \qquad
   \mathrm{close}(i, k, {}^\Theta \mathsf{b}(y)) := \begin{cases} {}^{\Theta'} \mathsf{b}(y) & (y < k + |\Theta|) \\ {}^{\Theta'} \mathsf{b}(y + 1) & (y \ge k + |\Theta|) \end{cases}$$
   （ここで $\Theta'$ は要素ごとに $k$ を $+1$ ずつ増やして適用した列であり，`app`・`uop` は $k + |\Theta|$ で再帰，`lvl` は ${}^{\Theta'} \underline{b}$，`pi` は $\Psi$ を $k + |\Theta|$ から，$B$ を $k + |\Theta| + |\Psi|$ で再帰する）．状態 $(i+1, 0)$ で整形式な任意の式 $Q$ と状態 $(i, 1)$ で整形式な任意の $\mathrm{mk\_pi}$ 正規式 $R$ に対し，**$\mathrm{open}(i, \mathrm{close}(i, 0, Q)) \equiv Q$ かつ $\mathrm{close}(i, 0, \mathrm{open}(i, R)) \equiv R$** が厳密に成り立つ．

## 4. 2軸依存型体系 $\mathbf{V}^\Pi_{\mathrm{LN}}$ の型規則・計算規則とメタ性質

### 4.1 二層環境 $(\Gamma \mid \Delta) \in \mathbf{Ctx}_{(i, n)}$ と無変換パラメータ参照

状態 $(i, n) \in \mathbb{D} \times \mathbb{N}$ における型環境は，**自由パラメータ環境 $\Gamma \in \mathbf{LCtx}_i$** と **局所束縛環境 $\Delta \in \mathbf{ICtx}_n$**（$|\Delta| = n$）の対 $(\Gamma \mid \Delta)$ で構成される．

* **自由パラメータ環境 $\Gamma \in \mathbf{LCtx}_i$**：$x < i$ なる有限個の座標 $x \in \mathbb{D}$ に，**導入時点で Locally Closed な型 $A_x$** を割り当てる部分写像である（空環境 $\emptyset_i$，空スロット拡張 $\mathrm{pad}_r(\Gamma) \in \mathbf{LCtx}_{i+r}$，切り落とし $\Gamma|_{< j} \in \mathbf{LCtx}_j$，および右端1パラメータ拡張 $(\Gamma, i \mapsto A) \in \mathbf{LCtx}_{i+1}$，シフト $\Gamma^k(z) := (\Gamma(z - k))^k$ をもつ）．
* **局所束縛環境 $\Delta \in \mathbf{ICtx}_n$**：$\Gamma$ の上に積まれた長さ $n$ の型列 $\cdot$ または $(\Delta', B)$ である（テレスコープ拡張 $(\Delta, \Phi) \in \mathbf{ICtx}_{n + |\Phi|}$ および末尾切り落とし $\Delta|_{\mathrm{drop}\ m} \in \mathbf{ICtx}_{n \stackrel{.}{-} m}$ をもつ）．
* **2つの型参照（`lookup_lvl` と `lookup_idx`）**：
  * **自由パラメータ参照（無変換・$O(1)$）**：$A_x$ は Locally Closed（未束縛 `bvar` なし）かつ自由パラメータはすべて $< x < i$ であるため，**任意の $(i, n)$ において一切のシフトなしにそのまま型となる**：
    $$\mathrm{lookup\_lvl}(\Gamma, x) := \Gamma(x) \qquad (x < i,\ \Gamma(x) = A_x)$$
  * **局所束縛変数参照**：$0 \le y < |\Delta|$ に対し，Index 軸のみで $y + 1$ 段引き上げる：
    $$\mathrm{lookup\_idx}\big((\Delta', B),\ 0\big) := B^{\uparrow 1}_0, \qquad \mathrm{lookup\_idx}\big((\Delta', B),\ y + 1\big) := \big(\mathrm{lookup\_idx}(\Delta',\ y)\big)^{\uparrow 1}_0$$

### 4.2 非 fibrant 有界レベル順序・累積部分型・$\mathbf{V}^\Pi_{\mathrm{LN}}$ の推論規則

宇宙レベルは **非 fibrant な有界ドメイン $\mathsf{Level}{<}\,u$（$0 < u$）** として導入し，型付け判断 `HasType` から完全に独立した 2 つの前段階関係（レベル前順序と 2 規則累積部分型）を先に定める．

#### 4.2.1 独立したレベル前順序（`LvlWf`, `LvlLe`, `LvlLt`）と 2 規則累積部分型（`Cumul`）

1. **整形式レベル式 $\Gamma \mid \Delta \vdash_{(i, n)} k\ \mathsf{lvl}$**：任意の極限階層 $\underline{\omega \cdot t}$（$t \in \mathbb{N}$）、後者 $k^+$、および文脈 $(\Gamma \mid \Delta)$ で $\mathsf{Level}{<}\,u$ 型を持つ変数 `bvar(y)` / `fvar(x)` からなる純粋な正規形部分構文（`LvlWf` 計 4 構成子；すべての `LvlWf` 式は並列簡約正規形であり，$k_1 \equiv k_2 \implies k_1 = k_2$）．
2. **順序数評価上の前順序 $\le_{\Gamma \mid \Delta}$ / $<_{\Gamma \mid \Delta}$**：順序数 $\omega^2 = \mathbb{N} \times \mathbb{N}$（`ord_w2` の辞書式順序）上で文脈内の全制約 $x < u$・$y < u$ を満たすすべての評価 $(F, B)$ において $\llbracket k \rrbracket \le \llbracket \ell \rrbracket$（resp. $\llbracket k \rrbracket < \llbracket \ell \rrbracket$）が成り立つこととして定義する（`theories/Levels.v`）．すべての整形式文脈は全ゼロ評価 $(0, 0)$ を許容するため，任意の開文脈でも非反射律 $\neg(k <_{\Gamma \mid \Delta} k)$ が成立する．
3. **2 規則累積部分型 $\Gamma \mid \Delta \vdash_{(i, n)} A \preceq B$（`Cumul`）**：
   $$
   \frac{A \equiv B}{\Gamma \mid \Delta \vdash_{(i, n)} A \preceq B} \text{ cum-conv} \qquad
   \frac{A \equiv {}^{()}\mathcal{U}(k) \quad \Gamma \mid \Delta \vdash_{(i, n)} k \le \ell \quad {}^{()}\mathcal{U}(\ell) \equiv B}{\Gamma \mid \Delta \vdash_{(i, n)} A \preceq B} \text{ cum-u}
   $$
   `HasType` に一切依存せず推移律・$\mathcal{U}$ 逆転・$\Pi$ 単射性・代入保存が成立する．

#### 4.2.2 相互帰納的判断（`WfCtx`, `WfDomAt`, `HasType` 9 規則, `WfTele`, `DefEq`）

1. **環境とドメインの整形式性（$\mathsf{Level}{<}\,u$ は非 fibrant であり，どの $\mathcal{U}(k)$ にも属さない）**：
   $$
   \frac{\Gamma \mid \Delta \vdash_{(i, n)} A : {}^{()}\mathcal{U}(k)}{\Gamma \mid \Delta \vdash_{(i, n)} A\ \mathsf{dom}_k} \text{ dom-ty} \qquad
   \frac{\vdash_{(i, n)} (\Gamma \mid \Delta)\ \mathrm{ctx} \quad \Gamma \mid \Delta \vdash_{(i, n)} 0 < u \quad \Gamma \mid \Delta \vdash_{(i, n)} k\ \mathsf{lvl}}{\Gamma \mid \Delta \vdash_{(i, n)} {}^{()}(\mathsf{Level}{<}\,u)\ \mathsf{dom}_k} \text{ dom-lvl}
   $$
   条件 $0 < u$ により空な $\mathsf{Level}{<}\,0$ はドメインとして不適格となり，すべての有効な $\mathsf{Level}{<}\,u$ は必ず $0$ を要素に持つ．環境拡張 `c-lvl`・`c-idx` およびテレスコープ `t-cons` はいずれも $A\ \mathsf{dom}_k$ を前提とする．

2. **型付け判断 $\Gamma \mid \Delta \vdash_{(i, n)} M : T$（9 規則）**：
   - `h-bvar` / `h-fvar`：局所束縛変数および自由パラメータ参照（従来通りシフトゼロ）
   - `h-lvl`：$\vdash (\Gamma \mid \Delta)\ \mathrm{ctx} \land k <_{\Gamma \mid \Delta} u \implies \Gamma \mid \Delta \vdash k : {}^{()}(\mathsf{Level}{<}\,u)$
   - `h-univ`：$\vdash (\Gamma \mid \Delta)\ \mathrm{ctx} \land k <_{\Gamma \mid \Delta} \ell \implies \Gamma \mid \Delta \vdash {}^{()}\mathcal{U}(k) : {}^{()}\mathcal{U}(\ell)$（宇宙レベルが上位宇宙 $\ell$ に束縛される強累積宇宙形成）
   - `h-bind`：$A\ \mathsf{dom}_{k_a} \land (\Gamma \mid \Delta, A \vdash B : {}^{()}\mathcal{U}(k_b)) \land (\Gamma \mid \Delta, A \vdash b : B) \implies \Gamma \mid \Delta \vdash {}^{[A]} b : \Pi^{(A)} B$（コドメイン $B$ は fibrant に限るため $A \to \mathsf{Level}{<}\,u$ は排除される）
   - `h-prod`：$A\ \mathsf{dom}_k \land (\Gamma \mid \Delta, A \vdash B : {}^{()}\mathcal{U}(k^{\uparrow 1}_0)) \implies \Gamma \mid \Delta \vdash \Pi^{(A)} B : {}^{()}\mathcal{U}(k)$（上限演算子 `⊔` なしの単一レベル閉包；非 fibrant な $\mathsf{Level}{<}\,u$ をドメインとする多相型 $\Pi (\alpha : \mathsf{Level}{<}\,u).\, B$ 自体は $\mathcal{U}(u)$ に属する fibrant 型になる）
   - `h-app`：$M : \Pi^{(A)} B \land P : A \implies {}^{()}(M\ P) : \mathrm{sub\_idx}(P, 0, B)$
   - `h-seal`：モード `seal_mode`（`SLocal` / `STotal`）に応じた環境 `seal_env m G i` 上の fibrant 項 $e : T : \mathcal{U}(k)$ の $O(1)$ シール導入（旧 `h_lc`・`h_unbox` の統合）
   - `ty-cumul`：$M : A \land A \preceq B \land B : {}^{()}\mathcal{U}(k) \implies M : B$（`conv` と強累積性を 1 規則に統合）

3. **定義的等式判断 `DefEq`**：`eq-cumul`・$(\beta)$・$(\eta)$・シール展開等式・各合同規則により両端の型保存（`defeq_typed`）を満たす．

### 4.3 基本メタ定理と具体例

1. **型整形式性（Type Validity）・非 fibrant 性・自己包含宇宙の不可能性**：
   * $\Gamma \mid \Delta \vdash_{(i, n)} M : T$ ならば $\vdash_{(i, n)} (\Gamma \mid \Delta) \text{ ctx}$ かつある $k$ で $\Gamma \mid \Delta \vdash_{(i, n)} T\ \mathsf{dom}_k$（特に非レベル型なら $T : {}^{()}\mathcal{U}(k)$）．
   * **非 fibrant 性（`nonfibrant_levellt`）・非空性（`inhabited_levellt`）・レベルコドメイン不在（`no_level_codomain`）**：いかなる文脈でも $\mathsf{Level}{<}\,u : \mathcal{U}(k)$ および $\Pi^{(A)}(\mathsf{Level}{<}\,u)$ は型付け不能であり，すべての有効な $\mathsf{Level}{<}\,u$ は $0$ を要素に持つ．
   * **開文脈での Girard 循環不可能性（`no_self_universe`）**：任意の整形式文脈（開文脈含む）において $\neg(\Gamma \mid \Delta \vdash_{(i, n)} {}^{()}\mathcal{U}(k) : {}^{()}\mathcal{U}(k))$．
   * 任意の $k \in \mathbb{Z}$ に対し，$\Gamma \mid \Delta \vdash_{(i, n)} M : T \iff \Gamma^k \mid \Delta^k \vdash_{(i+k, n)} M^k : T^k$．特に $\emptyset_i \mid \Delta \vdash_{(i, n)} M : T$（Parameter-Free 判断）では判断自体が基点 $i \in \mathbb{D}$ に一切依存しない．
2. **両軸の依存弱化定理（右端パラメータ拡張のゼロコスト性）**：
   * **Level 右端拡張（変換ゼロ）**：$\Gamma \mid \Delta \vdash_{(i, n)} M : T$ かつ $\vdash_{(j, 0)} (\Gamma' \mid \cdot) \text{ ctx}$ が $\Gamma \subseteq \Gamma'$（$i \le j$）を満たすならば，**式を一切書き換えることなく** $\Gamma' \mid \Delta \vdash_{(j, n)} M : T$ が成り立つ．
   * **Index 挿入弱化**：$\Gamma \mid \Delta \vdash_{(i, n)} \Xi \text{ tele}$（$|\Xi| = m$）かつ $|\Upsilon| = c$ のとき，$\Gamma \mid \Delta, \Upsilon \vdash_{(i, n+c)} P : T$ ならば $\Gamma \mid \Delta, \Xi, \Upsilon^{\uparrow m}_0 \vdash_{(i, n+m+c)} P^{\uparrow m}_c : T^{\uparrow m}_c$．特に $n = c = 0$（Locally Closed）ならばシフトゼロで任意の局所環境へ弱化できる．
3. **両軸の依存代入定理・主語簡約・軸間同型定理**：
   * **Index 代入・Level 代入（シフトゼロ代入）・主語簡約（`subject_reduction_pstep`/`msteps`/`step`）** がすべて無条件に成立する（Index リネーム・Index 代入・Level 弱化・並列 Level 代入／シフトはすべて単一の一般文脈射定理 `Typing_mor` のインスタンスとして導出される）．
   * **軸間同型（`open` $\leftrightarrow$ `close`）**：fibrant 仮定 $\Gamma \mid \cdot \vdash_{(i, 0)} A : {}^{()}\mathcal{U}(k)$ のもとで，`TLc` シール安全性条件付きで $(\Gamma, i \mapsto A \mid \cdot) \vdash_{(i+1, 0)} Q : T$ と $(\Gamma \mid A) \vdash_{(i, 1)} R : U$ が `open`/`close` で 1 対 1 に対応し（`typing_isomorphism`），非 fibrant レベル束縛 $\mathsf{Level}{<}\,u$（$0 < u$）についても `hastype_open_lvl` が成り立つ．
4. **強累積性と有界レベル多相の定理・具体例**：
   * **強累積性・基底持ち上げ・多階層極限・後者宇宙・$\eta$ 関数持ち上げ**：$m < k \implies \mathcal{U}_m : \mathcal{U}_k$（`usort_in_usort`），$t_1 < t_2 \implies \omega \cdot t_1 < \omega \cdot t_2$（`lim_lt_lim`），$\omega \cdot t + m < \omega \cdot (t + 1)$（`lim_plus_lt_next`），$A : \mathcal{U}(0) \implies A : \mathcal{U}(\ell)$（`cumul_zero_any`），$k < \omega \implies \mathcal{U}(k) : \mathcal{U}(k^+) : \mathcal{U}(\omega)$（`univ_succ_poly`），および $\eta$ 展開による関数コドメイン累積（`eta_cumul_codomain`）．
   * **有限・超限宇宙 $\mathcal{U}(u)$ 内に閉じる有界多相恒等関数と自己適用**：
     $$\mathrm{Id\_poly\_ty}(u) := {}^{()}\big(\Pi^{(\mathsf{Level}{<}\,u,\ \mathcal{U}(\mathsf{b}(0)),\ \mathsf{b}(0))} \mathsf{b}(1)\big) : {}^{()}\mathcal{U}(u), \qquad \mathrm{I\_poly\_bounded}(u) := {}^{(\mathsf{Level}{<}\,u,\ \mathcal{U}(\mathsf{b}(0)),\ \mathsf{b}(0))} \mathsf{b}(0)$$
     は `abs` なしの単一葉ノードのまま任意の $0 < u$（特に $u = \omega$ で全有限宇宙多相）で型付けでき（`Id_poly_ty_typed`, `I_poly_bounded_typed`, `I_poly_omega_typed`），有限宇宙 $\mathcal{U}_2$ 上の自己適用（`I_poly_self_app`）に加え，超限宇宙 $\mathcal{U}(\omega \cdot 2)$ 上で全有限宇宙多相恒等関数 `I_poly_bounded ω` 自身を適用する超限自己適用（`I_poly_omega_self_app`）も直接計算一致と型付けが成立する．
   * **シフトゼロ高階型族適用（`Endo_twice`）**：$\mathrm{Endo} := {}^{({}^{()} \mathcal{U}_0)}\big(\Pi^{({}^{()} \mathsf{b}(0))} ({}^{()} \mathsf{b}(1))\big)$ と Locally Closed な自由型パラメータ $T := {}^{()} \mathsf{f}(x)$ に対し，$\mathrm{Endo} @ (\mathrm{Endo} @ T) \equiv {}^{()}\big(\Pi^{({}^{()}(\Pi^{(T)} T),\; T)} T\big)$ が両軸シフトゼロで直接平坦化簡約される．

## 5. 直交2軸モード理論 $\mathcal{M}_{\mathbb{D} \times \mathbb{N}}$ と Multimodal 拡張

### 5.1 厳密2-圏 $\mathcal{M}_{\mathbb{D} \times \mathbb{N}}$ と4モード格子

Level モード理論 $\mathcal{M}_{\mathbb{D}}$ と Index モード理論 $\mathcal{M}_{\mathbb{N}}$ の厳密2-圏としての直積 $\mathcal{M}_{\mathbb{D} \times \mathbb{N}} := \mathcal{M}_{\mathbb{D}} \times \mathcal{M}_{\mathbb{N}}$ をとると，以下の**4つのモード（0-射）の格子**が定まる．

| モード | 直積成分 | 前層意味論 | 内層 $\mathbf{V}^\Pi_{\mathrm{LN}}$ における意味 |
| :--- | :---: | :--- | :--- |
| **$\mathbf{g}$（完全大域モード）** | $(\mathbf{g}, \mathbf{g})$ | $\mathbf{Set}$ | `fvar` も未束縛 `bvar` も含まない**完全閉項**・純粋データ |
| **$\mathbf{l}$（局所閉パラメータモード）** | $(\mathbf{d}, \mathbf{g})$ | $\mathbf{Set}^{(\mathbb{D}, \le)}$ | 未束縛 `bvar` を一切含まない **Locally Closed 項**（$\Delta = \cdot,\ n = 0$；Level 版 $\mathbf{V}^\Pi$ に相当） |
| **$\mathbf{b}$（束縛テンプレートモード）** | $(\mathbf{g}, \mathbf{i})$ | $\mathbf{Set}^{(\mathbb{N}, \le)}$ | `fvar` を一切含まない**始点非依存テンプレート**（$\Gamma = \emptyset_i$；Index 版 $\mathbf{V}^\Pi_{\mathrm{idx}}$ に相当） |
| **$\mathbf{m}$（2軸統合モード）** | $(\mathbf{d}, \mathbf{i})$ | $\mathbf{Set}^{(\mathbb{D}, \le) \times (\mathbb{N}, \le)}$ | `fvar` と未束縛 `bvar` の双方を許容する **$\mathbf{V}^\Pi_{\mathrm{LN}}$ の一般判断** $(\Gamma \mid \Delta) \vdash_{(i, n)}$ |

```mermaid
flowchart TD
    G["g = (g, g) : 完全大域モード [Set]"]
    L["l = (d, g) : Locally Closed モード [Set^(D, ≤)]"]
    B["b = (g, i) : Parameter-Free モード [Set^(N, ≤)]"]
    M["m = (d, i) : 2軸統合モード [Set^(D×N)]"]
    G <-->|"△_lvl ⊣ glob_lvl"| L
    G <-->|"△_idx ⊣ glob_idx ⊣ codisc_idx"| B
    L <-->|"△_idx ⊣ glob_idx ⊣ codisc_idx"| M
    B <-->|"△_lvl ⊣ glob_lvl"| M
```

**主モード $\mathbf{m}$ 上の基本モダリティ（1-射）**

| モダリティ $\mu : \mathbf{m} \to \mathbf{m}$ | 直積定義 | 意味論 $(\mu A)(i, n)$ | 左完全ロック | 型理論的・実装的な意味 |
| :--- | :--- | :--- | :---: | :--- |
| $\mathsf{sh}^{\mathrm{lvl}}_k$ ($k \in \mathbb{Z}$) | $(\mathsf{sh}_k, \mathrm{id}_{\mathbf{i}})$ | $A(i + k,\ n)$ | ○ | 自由パラメータ座標の $+k$ 可逆平行移動（$\mathsf{fresh}^{\mathrm{lvl}}_r := \mathsf{sh}^{\mathrm{lvl}}_{-r}$） |
| $\Box_{\mathrm{lvl}}$ | $(\Box_{\mathbb{D}}, \mathrm{id}_{\mathbf{i}})$ | $\lim_{j \in \mathbb{D}} A(j,\ n)$ | ○ | モード $\mathbf{b}$ 経由の**パラメータ閉鎖コモナド**（`fvar` 非出現） |
| $\mathsf{next}^{\mathrm{idx}}_m$ ($m \in \mathbb{N}$) | $(\mathrm{id}_{\mathbf{d}}, \mathsf{next}_m)$ | $A(i,\ n + m)$ | $m=0$ のみ | 局所 index スロット $m$ 個の先読みモナド |
| $\mathsf{fresh}^{\mathrm{idx}}_m$ ($m \in \mathbb{N}$) | $(\mathrm{id}_{\mathbf{d}}, \mathsf{fresh}_m)$ | $A(i,\ n \stackrel{.}{-} m)$ | ○ | 直近 $m$ 個の局所束縛 `bvar` への非依存性コモナド |
| $\Box_{\mathrm{idx}}$ | $(\mathrm{id}_{\mathbf{d}}, \Box_{\mathbb{N}})$ | $A(i,\ 0)$ | ○ | モード $\mathbf{l}$ 経由の **Locally Closed (`lc`) コモナド**（未束縛 `bvar` 皆無） |
| $\sharp_{\mathrm{idx}}$ | $(\mathrm{id}_{\mathbf{d}}, \sharp_{\mathbb{N}})$ | $n=0$ で $A(i,0)$，$n>0$ で $1$ | ○ | 束縛の途中（$n>0$）で免除され `lc` 境界（$n=0$）でのみ有効な閉様相 |
| $\Box_{\mathrm{tot}} := \Box_{\mathrm{lvl}} \circ \Box_{\mathrm{idx}}$ | $(\Box_{\mathbb{D}}, \Box_{\mathbb{N}})$ | $\lim_{j \in \mathbb{D}} A(j,\ 0)$ | ○ | モード $\mathbf{g}$ 経由の**完全閉項コモナド**（全自由変数皆無） |

**直交可換律と代数的特徴**：
1. **完全直交可換性**：極限 $\lim_{j \in \mathbb{D}}$・有向余極限 $\mathrm{colim}_{\mathbb{D}}$ は Index 軸の評価 $\mathrm{ev}_0$ や前合成 $(S_m)^*, (p_m)^*$ と点ごとに交換するため，**すべての Level 軸モダリティ $\mu_{\mathrm{lvl}} \in \{\mathsf{sh}^{\mathrm{lvl}}_k, \Box_{\mathrm{lvl}}\}$ とすべての Index 軸モダリティ $\nu_{\mathrm{idx}} \in \{\mathsf{next}^{\mathrm{idx}}_m, \mathsf{fresh}^{\mathrm{idx}}_m, \Box_{\mathrm{idx}}, \sharp_{\mathrm{idx}}\}$ は厳密に（または標準自然同型で）可換**である：
   $$\mu_{\mathrm{lvl}} \circ \nu_{\mathrm{idx}} \;\cong\; \nu_{\mathrm{idx}} \circ \mu_{\mathrm{lvl}}$$
   特に並進不変な `lc` 境界閉様相 $\mathsf{sh}^{\mathrm{lvl}}_k \circ \sharp_{\mathrm{idx}} = \sharp_{\mathrm{idx}} \circ \mathsf{sh}^{\mathrm{lvl}}_k$ が成り立つ一方，Level 軸には原点がないため $\sharp_{\mathrm{lvl}}$ は存在せず自由パラメータの $\alpha$ 不変性が維持される．
2. **軸ごとの代数則の継承**：Level 軸の $\mathbb{Z}$-群律，Index 軸の双巡回モノイド則（内部随伴 $\mathsf{next}^{\mathrm{idx}}_m \dashv \mathsf{fresh}^{\mathrm{idx}}_m$ と $\mathsf{next}^{\mathrm{idx}}_m \circ \mathsf{fresh}^{\mathrm{idx}}_m \cong \mathrm{id}_{\mathbf{m}}$，および $\Pi$ との構文的同型交換），2-射フィルトレーション $\Box_{\mathrm{tot}} \Rightarrow \Box_{\mathrm{idx}} \Rightarrow \cdots \Rightarrow \mathsf{fresh}^{\mathrm{idx}}_1 \Rightarrow \mathrm{id}_{\mathbf{m}} \Rightarrow \mathsf{next}^{\mathrm{idx}}_1 \Rightarrow \cdots$ および $\Box_{\mathrm{idx}} \Rightarrow \mathrm{id}_{\mathbf{m}} \Rightarrow \sharp_{\mathrm{idx}}$ がすべてそのまま成立する．

### 5.2 外層 MTT と内層 $\mathbf{V}^\Pi_{\mathrm{LN}}$ への内在化（外付け `lc` 述語の消去）

外層 MTT では標準の依存様相規則（`m-var`, `m-form`, `m-intro`, `m-elim`, `m-coe`）が4モード格子上でそのまま動作する．

内層1階構文 $\mathbf{V}^\Pi_{\mathrm{LN}}$ においては，4モード格子の各部分空間が2軸環境 $(\Gamma \mid \Delta)$ の形状と1対1に対応する：
* **モード $\mathbf{l}$（$\Box_{\mathrm{idx}}$ の像）** $\longleftrightarrow$ **$\Delta = \cdot$（$n = 0$）の判断 $\Gamma \mid \cdot \vdash_{(i, 0)} L : T$**．従来の Locally Nameless で構文外に課していた `lc L` 述語が，「項がモード $\mathbf{l}$（または様相型 $\langle \Box_{\mathrm{idx}} \mid T \rangle$）に属すること」として型体系内部に完全に統合される．
* **モード $\mathbf{b}$（$\Box_{\mathrm{lvl}}$ の像）** $\longleftrightarrow$ **$\Gamma = \emptyset_i$ の判断 $\emptyset_i \mid \Delta \vdash_{(i, n)} B : T$**（基点 $i$ 非依存の純粋 index 構文）．
* **モード $\mathbf{g}$（$\Box_{\mathrm{tot}}$ の像）** $\longleftrightarrow$ **$\emptyset_i \mid \cdot \vdash_{(i, 0)} C : T_0$**（基点 $i$ にも局所環境にも依らない完全閉項）．

### 5.3 $(\eta)$ 規則のシフト消滅と2段階 $O(1)$ 走査回避拡張 $\mathbf{V}^\Pi_{\mathrm{LN},\Box}$

1. **依存 $(\eta)$ 規則と Locally Closed 境界でのシフト自動消滅**：
   一般の2軸環境 $(\Gamma \mid \Delta)$ における依存 $(\eta)$ 規則は，Index 軸の $\varepsilon^{\mathrm{idx}}_1$（$(\_)^{\uparrow 1}_0$）を用いて以下で与えられる：
   $$\frac{\Gamma \mid \Delta \vdash_{(i, n)} M_0 : \Pi^{(A)} B}{\Gamma \mid \Delta \vdash_{(i, n)} {}^{(A)}\big(M_0^{\uparrow 1}_0\ {}^{()} \mathsf{b}(0)\big) = M_0 : \Pi^{(A)} B} \ (\eta)$$
   特に通常のトップレベルや自由パラメータ環境下での推論にあたる **Locally Closed 状態（$\Delta = \cdot,\ n = 0$）では，$M_0$ が未束縛 `bvar` を一切持たないため $M_0^{\uparrow 1}_0 \equiv M_0$ となり，引き上げ走査すら一切伴わない `${}^{(A)}(M_0\ {}^{()} \mathsf{b}(0)) = M_0$`** がそのまま成立する（コドメイン型についても，$B$ の未束縛 `bvar` が $0$ のみであるため $B^{\uparrow 1}_1 \equiv B$ かつ $\mathrm{sub\_idx}({}^{()} \mathsf{b}(0), 0, B) \equiv B$ と無変換で閉じる）．

2. **2段階の $O(1)$ 走査回避シール（`lc` ノードと `unbox` ノード）**：
   内層構文に，$\Box_{\mathrm{idx}}$ に対応する**局所閉シール $\mathsf{lc}^\Phi(L)$**（長さ $|\Phi| + |L|$）と，$\Box_{\mathrm{tot}}$ に対応する**完全閉シール $\mathsf{unbox}^\Phi(C)$**（長さ $|\Phi| + |C|$）を導入した拡張体系 $\mathbf{V}^\Pi_{\mathrm{LN},\Box}$ では，計算コストが2段階で削減される．
   * **完全閉シール $\mathsf{unbox}^\Phi(C)$**（前提：$\emptyset_{d_0} \mid \cdot \vdash_{(d_0, 0)} C : T_0$，基点 $d_0$ 非依存）：
     連結 $\Phi_1 \odot \mathsf{unbox}^{\Phi_2}(C) := \mathsf{unbox}^{\Phi_1 \cdot \Phi_2}(C)$ に加え，Index 引き上げ・Index 代入・Level 右シフト・Level 引き上げ・Level 代入の**全5演算すべてが $C$ の内部木を一切走査せず $O(1)$ で通過**する：
     $$\big(\mathsf{unbox}^\Theta(C)\big)^{\uparrow m}_c := \mathsf{unbox}^{\Theta^{\uparrow m}_c}(C), \quad \big(\mathsf{unbox}^\Phi(C)\big)^k := \mathsf{unbox}^{\Phi^k}(C), \quad \big(\mathsf{unbox}^\Theta(C)\big)^{[r]}_x := \mathsf{unbox}^{\Theta^{[r]}_x}(C)$$
     $$\mathrm{sub\_idx}(P, k, \mathsf{unbox}^\Theta(C)) := \mathsf{unbox}^{\Theta'}(C), \qquad \mathrm{sub\_lvl}(P, x, \mathsf{unbox}^\Theta(C)) := \mathsf{unbox}^{\Theta^\star}(C)$$
   * **局所閉シール $\mathsf{lc}^\Phi(L)$**（前提：$\Gamma \mid \cdot \vdash_{(i, 0)} L : T$，`fvar` は含み得るが未束縛 `bvar` は $0$ 個）：
     連結 $\Phi_1 \odot \mathsf{lc}^{\Phi_2}(L) := \mathsf{lc}^{\Phi_1 \cdot \Phi_2}(L)$ に加え，最も高頻度に実行される $(\beta)$ 簡約時の **Index 引き上げと Index 代入を $L$ の内部走査なしで $O(1)$ スキップ**する（Level 演算のみ $L$ の内部へ入る）：
     $$\big(\mathsf{lc}^\Theta(L)\big)^{\uparrow m}_c := \mathsf{lc}^{\Theta^{\uparrow m}_c}(L), \qquad \mathrm{sub\_idx}(P, k, \mathsf{lc}^\Theta(L)) := \mathsf{lc}^{\Theta'}(L)$$
     $$\big(\mathsf{lc}^\Phi(L)\big)^k := \mathsf{lc}^{\Phi^k}(L^k), \qquad \big(\mathsf{lc}^\Theta(L)\big)^{[r]}_x := \mathsf{lc}^{\Theta^{[r]}_x}(L^{[r]}_x), \qquad \mathrm{sub\_lvl}(P, x, \mathsf{lc}^\Theta(L)) := \mathsf{lc}^{\Theta^\star}(\mathrm{sub\_lvl}(P, x, L))$$
   * **二項適用 $@$ と型規則・展開等式**：
     どちらのシールも外側束縛消化は $\mathsf{box}^{A\Psi}(E) @ P := \mathsf{box}^{\mathrm{sub\_idx\_tele}(P, 0, \Psi)}(E)$ で $O(1)$ 処理され，$\Phi = ()$ のときは同種シール同士の定数畳み込み（$\mathsf{unbox}^{()}(C) @ \mathsf{unbox}^{()}(P_0) := \mathsf{unbox}^{()}(C @ P_0)$，$\mathsf{lc}^{()}(L) @ \mathsf{lc}^{()}(P_1) := \mathsf{lc}^{()}(L @ P_1)$）および一般項への**シフトゼロの $O(1)$ アンラップ**（$\mathsf{box}^{()}(E) @ P := E @ P$）で完結する．型規則と展開等式もシフトを一切含まない最小形となる：
     $$\frac{\emptyset_{d_0} \mid \cdot \vdash_{(d_0, 0)} C : T_0 \quad \Gamma \mid \Delta \vdash_{(i, n)} \Phi \text{ tele} : \ell}{\Gamma \mid \Delta \vdash_{(i, n)} \mathsf{unbox}^\Phi(C) : \Pi^\Phi T_0} \text{ unbox}, \qquad \Gamma \mid \Delta \vdash_{(i, n)} \mathsf{unbox}^\Phi(C) = \Phi \odot C : \Pi^\Phi T_0$$
     $$\frac{\Gamma \mid \cdot \vdash_{(i, 0)} L : T \quad \Gamma \mid \Delta \vdash_{(i, n)} \Phi \text{ tele} : \ell}{\Gamma \mid \Delta \vdash_{(i, n)} \mathsf{lc}^\Phi(L) : \Pi^\Phi T} \text{ lc}, \qquad \Gamma \mid \Delta \vdash_{(i, n)} \mathsf{lc}^\Phi(L) = \Phi \odot L : \Pi^\Phi T$$

## 6. 従来の Locally Nameless および ParamDTT との比較・展望

### 6.1 従来の Locally Nameless 表現との構造比較

| 課題 | 従来の Locally Nameless（Aydemir et al. 2008） | 本体系（$\mathbf{V}^\Pi_{\mathrm{LN}} + \mathcal{M}_{\mathbb{D} \times \mathbb{N}}$） |
| :--- | :--- | :--- |
| **ダングリング index の排除** | 構文とは別の帰納的述語 `lc M` を全補題に付与 | **状態 $(i, 0)$（モダリティ $\Box_{\mathrm{idx}}$ / モード $\mathbf{l}$）**として型判断自身に内蔵 |
| **束縛内部の型検査** | バインダを潜るたびに新名生成＋`open` 木走査 $O(\mathrm{size})$ | **$(\Gamma \mid \Delta, \Phi)$ への直接追加（`open` 走査ゼロ）** |
| **$(\beta)$ 簡約の実行** | `open` による代入後，再度 `close` できないか注意が必要 | **先頭連接 $\Phi \odot (M @ P)$ でその場で直接簡約** |
| **自由パラメータの名前空間** | 無順序アトム集合 $\mathbb{A}$（新名選択の補題 `cofinite quantification` が必要） | **順序付き $\mathbb{Z}$-torsor $\mathbb{D}$**（次の空き座標が常に右端 $i \in \mathbb{D}$ に決定論的に定まり `cofinite` 補題が不要） |
| **開いた巨大型の多重代入** | `open` ごとに木走査が発生 | **$\mathsf{lc}^{()}(L)$ シールにより Index 代入・引き上げを $O(1)$ で素通り** |

### 6.2 ParamDTT モダリティとの3軸直交合成への展望

本体系の2軸モード理論 $\mathcal{M}_{\mathbb{D} \times \mathbb{N}}$ は「自由パラメータの並進対称性（$\mathbb{D}$）」と「局所束縛スタックの開閉構造（$\mathbb{N}$）」を統制する構文的モダリティであり，型宇宙 $\mathcal{U}_0$ の表現非依存性を統制する **ParamDTT**（Bridge/Path 空間上の凝集モード理論 $\mathcal{M}_{\mathrm{Param}}$）と完全に直交する．したがって，3つのモード理論のテンソル積 $\mathcal{M}_{\mathbb{D}} \times \mathcal{M}_{\mathbb{N}} \times \mathcal{M}_{\mathrm{Param}}$（前層モデル $\mathbf{Psh}(\mathbf{BPCube})^{(\mathbb{D}, \le) \times (\mathbb{N}, \le)}$）をとることで，**① 自由パラメータも閉コンビネータもシフトしない2軸 `abs` なし構文，② 2段階の $O(1)$ 走査スキップ，③ `Inductive` を用いない Church 符号化データ（$\mathsf{CNat}, \mathsf{CSig}, W$ 型）に対する内部依存除去と Path 等号**を単一の様相依存型理論の上で矛盾なく統合することができる．
