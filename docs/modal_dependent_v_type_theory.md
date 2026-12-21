# 区間束縛依存型理論 $\mathbf{V}^\Pi$ と束縛深さのモード理論 $\mathcal{M}_{\mathbb{D}}$

佐藤雅彦・中野圭介「$\lambda$ 計算の代数と幾何」（TPP 2024）で提案された `abs` なし・$\alpha$ 同値なし・$(\xi)$ 規則なしの $\lambda$ 計算体系 $\mathbf{V}$ を出発点として，これを単純型 $\mathbf{V}^\to$・依存型 $\mathbf{V}^\Pi$ へ拡張し，さらに束縛深さ（de Bruijn level の座標空間）を非 fibrant な順序付き $\mathbb{Z}$-torsor $\mathbb{D}$ および Multimodal Type Theory (MTT) のモード理論 $\mathcal{M}_{\mathbb{D}}$ として定式化した自己完結的な理論仕様書である．

## 1. 理論の背景と全体像

従来の名前付き $\lambda$ 計算では，変数束縛を担う抽象構成子 $\lambda x. M$（`abs`）が存在するため，束縛変数の名前替えに関する $\alpha$ 同値（$M \equiv_\alpha N$），束縛の下での等式推論を許す $(\xi)$ 規則，および変数捕獲を回避する代入定義が必要となる．de Bruijn index は $\alpha$ 同値を消去するものの，外側の自由変数やテレスコープ（依存型文脈）の番号が束縛を潜るたびに変動するという欠点をもつ．

これに対し，木の根（外側）から内側へ向かって束縛深さを数える **de Bruijn level** を採用し，「各構文ノード自身がそこで導入される束縛変数の区間文脈を先頭に保持する」ように設計されたのが $\mathbf{V}$ である．本理論 $\mathbf{V}^\Pi + \mathcal{M}_{\mathbb{D}}$ は，この設計原理を保ったまま依存型理論および様相型理論へと引き上げたものであり，以下の特徴をもつ．

1. **`abs` 構成子の完全消去**：1階構文の項・型・高階型族のすべてが，先頭に $\lambda$ テレスコープ区間 $i^\Phi$ を伴う基本4種のノード（変数 `var`・適用 `app`・宇宙 `sort`・依存積 `pi`，および閉項配置拡張 $\mathbf{V}^\Pi_{\Box}$ における `unbox`）のみで束縛変数名なしに表現される．
2. **$n : \mathbb{N}$ からテレスコープ $\Phi$ への代数的持ち上げ**：型なし体系 $\mathbf{V}$ における区間長 $n : \mathbb{N}$ を，単純型では型列モノイドの要素 $\Phi : \mathbf{Ty}^*$ へ，依存型では数直線上の道（テレスコープ）$\Phi = (A_0, \dots, A_{n-1})$ へと置き換える．長さ関数 $|\Phi| \in \mathbb{N}$ はそのまま型消去を与える．
3. **シフト不要のテレスコープ連結と自然な依存弱化**：de Bruijn level は絶対座標であるため，テレスコープの連結 $\odot$ は番号の付け替えを一切伴わない単なるリスト連接 $\Phi \cdot \Psi$ となる．また，元体系のレベル引き上げ演算 $P^{[n]}_x$ が，高階依存型を含む任意の型に対する依存弱化（weakening）と完全に一致する．
4. **非 fibrant な束縛深さ空間 $\mathbb{D}$ とモード理論 $\mathcal{M}_{\mathbb{D}}$**：始点 $i$ が住む空間を「原点をもたない順序付き $\mathbb{Z}$-torsor $\mathbb{D}$」（fibrant 宇宙 $\mathcal{U}_\ell$ に属さない外層型）として捉え，その代数を MTT のモード理論（厳密2-圏 $\mathcal{M}_{\mathbb{D}}$）として内部化する．これにより，シフト同変性・直近変数への非依存性（freshness）・$(\eta)$ 規則の非出現条件・閉項のゼロコスト弱化がすべて型とモダリティによって統制される．

| 階層 | 文脈表現 | 構文ノード（すべて `abs` なし） | 束縛深さの扱い |
| :--- | :--- | :--- | :--- |
| 型なし $\mathbf{V}$ | 区間 $i^n$ ($n : \mathbb{N}$) | $i^n x$, $i^n(M\ P)$ | 整数 $\mathbb{Z}$ と右シフト $M^k$ |
| 単純型 $\mathbf{V}^\to$ | 型列区間 $i^\Phi$ ($\Phi : \mathbf{Ty}^*$) | $i^\Phi x$, $i^\Phi(M\ P)$ | 型は深さ不変・項のみ $\mathbb{Z}$ シフト |
| 依存型 $\mathbf{V}^\Pi$ | テレスコープ区間 $i^\Phi$ ($\Phi : (\Lambda^\Pi)^*$) | $i^\Phi x$, $i^\Phi(M\ P)$, $i^\Phi \mathcal{U}_\ell$, $i^\Phi(\Pi^\Psi B)$ | 環境・項・型への対角 $\mathbb{Z}$ シフト |
| 様相依存型 $\mathbf{V}^\Pi + \mathcal{M}_{\mathbb{D}}$ | 外層ロック付き文脈と内層区間 $i^\Phi$ | 上記 ＋ `unbox`（内層 $\mathbf{V}^\Pi_{\Box}$）／様相項（外層 MTT） | 非 fibrant torsor $\mathbb{D}$ と2-圏 $\mathcal{M}_{\mathbb{D}}$ |

## 2. 束縛深さの空間 $\mathbb{D}$：非 fibrant な順序付き $\mathbb{Z}$-torsor

### 2.1 $\mathbb{D}$ の公理系

束縛深さ（座標）の空間 $\mathbb{D}$ は，整数環 $\mathbb{Z}$ 全体ではなく，加法群 $(\mathbb{Z}, +, 0)$ が自由かつ推移的に作用する**順序付き1次元離散アフィン直線（順序付き $\mathbb{Z}$-torsor）**である．$\mathbb{D}$ 上で許容される基本演算は以下の2つのみである．

* **平行移動**：$(i, k) \mapsto i +_{\mathbb{D}} k : \mathbb{D} \times \mathbb{Z} \to \mathbb{D}$（以下，誤解のおそれがない限り単に $i + k$ と記す）
* **相対差**：$(j, i) \mapsto j -_{\mathbb{D}} i : \mathbb{D} \times \mathbb{D} \to \mathbb{Z}$（単に $j - i$ と記す）

これらは任意の $i, j \in \mathbb{D}$ および $k_1, k_2 \in \mathbb{Z}$ に対して以下の4公理を満たす．

$$
i + 0 = i, \qquad (i + k_1) + k_2 = i + (k_1 + k_2), \qquad (i + k_1) - i = k_1, \qquad i + (j - i) = j
$$

$\mathbb{D}$ 上の狭義・広義順序は原点に依存せず相対差のみから定義される．

$$
x < y \;\Longleftrightarrow\; 0 < (y - x), \qquad x \le y \;\Longleftrightarrow\; 0 \le (y - x)
$$

$\mathbb{D}$ には特権的な原点 $0 \in \mathbb{D}$ も座標の乗算も存在しない（具体的な整数表現と対応づける際にのみ，外部から任意の基点 $d_0 \in \mathbb{D}$ を1つ選んで $\mathbb{D} \cong \mathbb{Z}$ と同一視する）．

### 2.2 非 fibrant 性とその役割

型理論において $\mathbb{D}$ は，Cubical Type Theory における区間型 $\mathbb{I}$ や宇宙多相におけるレベル型 $\mathsf{Level}$ と同様，**いかなる fibrant 宇宙 $\mathcal{U}_\ell$ にも属さない非 fibrant な外層インデックス・ソート（判断 $\Gamma \vdash_i M : T$ と構文ノードを添字づけるパラメータ空間）**として扱われる．1階の対象言語 $\Lambda^\Pi$ 自体は $\mathbb{D}$ 型の変数や直接量化を持たず，「全深さにわたる一様な族」という外層量化は第5章の大域モダリティ $\mathsf{glob}$ / $\Box$ として内部化される．

| 観点 | Cubical 区間 $\mathbb{I}$ | 宇宙レベル $\mathsf{Level}$ | 束縛深さ空間 $\mathbb{D}$ |
| :--- | :--- | :--- | :--- |
| 代数・順序構造 | De Morgan 代数 $(0, 1, \wedge, \vee, \neg)$ | 半束＋後者 $(0, \mathsf{suc}, \sqcup)$ | 順序付き $\mathbb{Z}$-torsor $(<, +\,k, -)$ |
| 非 fibrant 制約 | $\mathbb{I} \notin \mathcal{U}_\ell$（端点での分岐不可） | $\mathsf{Level} \notin \mathcal{U}_\ell$（値での分岐不可） | $\mathbb{D} \notin \mathcal{U}_\ell$（絶対座標での分岐不可） |
| 強制される対称性 | 連続性・キューブ射の関手性 | 宇宙多相性（上方シフト不変性） | $\mathbb{Z}$-シフト同変性（始点非依存・$\alpha$ 不変性） |
| 内部化された外層量化 | Path 型 $\mathsf{Path}_A(a_0, a_1)$ | 宇宙多相量化 $\forall (\ell : \mathsf{Level}). A$ | 大域閉項モダリティ $\mathsf{glob}$ / $\Box$ |

もし $\mathbb{D}$ が $\mathcal{U}_0$ に属する通常の帰納型（パターンマッチ可能な型）であれば，「現在の束縛深さ $i$ が偶数か奇数かで挙動を変える項」が記述可能となり，束縛深さをずらしても項の意味が変わらないという $\alpha$ 不変性（シフト同変性）が破壊される．$\mathbb{D}$ から fibrant 型への除去規則（場合分け）を禁止することで，理論内のすべての構成が自動的に平行移動に対して同変となる．

## 3. 統合構文空間 $\Lambda^\Pi$ と基本代数演算

### 3.1 補助構文空間 $\Lambda^\Pi$

依存型理論では型の中に項が現れ，さらに型を返す関数（型族）も $\beta$ 簡約されるため，項・型・型族を単一の補助構文空間 $\Lambda^\Pi$ に統合する．$\Lambda^\Pi$ の要素（式）は以下の4規則のみで帰納的に定義される．ここで $\Phi, \Psi \in (\Lambda^\Pi)^*$ は $\Lambda^\Pi$ の要素の有限列（空列を $()$，先頭追加を $A\Phi$，連接を $\Phi \cdot \Psi$，長さを $|\Phi| \in \mathbb{N}$ と記す）である．

$$
\frac{i : \mathbb{D} \quad \Phi : (\Lambda^\Pi)^* \quad x : \mathbb{D}}{i^\Phi x : \Lambda^\Pi} \text{ var} \qquad
\frac{i : \mathbb{D} \quad \Phi : (\Lambda^\Pi)^* \quad M : \Lambda^\Pi \quad P : \Lambda^\Pi}{i^\Phi(M\ P) : \Lambda^\Pi} \text{ app}
$$

$$
\frac{i : \mathbb{D} \quad \Phi : (\Lambda^\Pi)^* \quad \ell : \mathbb{N}}{i^\Phi \mathcal{U}_\ell : \Lambda^\Pi} \text{ sort} \qquad
\frac{i : \mathbb{D} \quad \Phi : (\Lambda^\Pi)^* \quad \Psi : (\Lambda^\Pi)^* \quad B : \Lambda^\Pi}{i^\Phi(\Pi^\Psi B) : \Lambda^\Pi} \text{ pi}
$$

すべての式 $M : \Lambda^\Pi$ は先頭に文脈 $i^\Phi$ をもち，以下を定める．

* **始点（start point）**：$\underline{M} := i \in \mathbb{D}$
* **束縛テレスコープ（binder telescope）**：$\overline{M} := \Phi \in (\Lambda^\Pi)^*$
* **長さ（length）**：$|M| := |\Phi| \in \mathbb{N}$

直観的な意味は以下の通りである．
1. $i^\Phi$ は座標 $i, i+1, \dots, i+|\Phi|-1$ に順次型 $\Phi = (A_0, A_1, \dots, A_{|\Phi|-1})$ を割り当てる **$\lambda$ 抽象のテレスコープ**を表す．ここで各 $A_k$ は先行する変数 $i, \dots, i+k-1$ に依存できるため，整形式な式では $\underline{A_k} = i + k$ を満たす（数直線 $\mathbb{D}$ 上の $i$ から $i + |\Phi|$ への有向道）．
2. $|M| = 0$（すなわち $\Phi = ()$）のとき，$i^{()} \mathcal{U}_\ell$ は深さ $i$ における第 $\ell$ 宇宙型，$i^{()}(\Pi^\Psi B)$ は深さ $i$ から始まるドメイン列 $\Psi$ と深さ $i + |\Psi|$ のコドメイン $B$ からなる**依存積型（$\Pi$ 型）**を表す．$\Pi^\Psi B$ 自体も束縛変数名を持たず，座標区間 $[i, i + |\Psi|)$ によって暗黙に束縛を行う．
3. $|M| > 0$（すなわち $\Phi \neq ()$）のとき，$i^\Phi \mathcal{U}_\ell$ や $i^\Phi(\Pi^\Psi B)$ は**型を返す関数（高階型族）**を表す．たとえば $\lambda(A : \mathcal{U}_0).(A \to A)$ は，`abs` を一切使わずに単一の `pi` ノード $i^{(i^{()} \mathcal{U}_0)}\big(\Pi^{((i+1)^{()} i)} ((i+2)^{()} i)\big)$ として表現される．

### 3.2 連結演算 $\odot$ と正規化 $\Pi$ 作用

始点 $i \in \mathbb{D}$，テレスコープ $\Phi \in (\Lambda^\Pi)^*$，および式 $M : \Lambda^\Pi$（整形式では $\underline{M} = i + |\Phi|$）に対し，**連結演算** $i^\Phi \odot M : \Lambda^\Pi$ を以下で定義する．

$$
\begin{align*}
i^\Phi \odot j^\Psi x &:= i^{\Phi \cdot \Psi} x \\
i^\Phi \odot j^\Psi(N\ P) &:= i^{\Phi \cdot \Psi}(N\ P) \\
i^\Phi \odot j^\Psi \mathcal{U}_\ell &:= i^{\Phi \cdot \Psi} \mathcal{U}_\ell \\
i^\Phi \odot j^\Psi(\Pi^\Xi B) &:= i^{\Phi \cdot \Psi}(\Pi^\Xi B)
\end{align*}
$$

de Bruijn level が絶対座標であるため，$\underline{M} = i + |\Phi|$ のとき $\Psi$ 内の第 $p$ 要素はすでに始点 $(i + |\Phi|) + p = i + (|\Phi| + p)$ をもっており，依存型であっても変数番号のシフトなしに単なる列の連接 $\Phi \cdot \Psi$ で連結が完結する．

同様に，空ドメイン $\Psi = ()$ の消去と入れ子になった純粋 $\Pi$ 型の平坦化を行う**正規化 $\Pi$ 構成子** $\mathrm{mk\_pi}(i, \Phi, \Psi, B)$ および**テレスコープの左 $\Pi$ 作用** $\Pi_i^\Psi B$ を以下で定義する．

$$
\mathrm{mk\_pi}(i, \Phi, \Psi, B) := \begin{cases}
i^\Phi \odot B & (\Psi = () \text{ のとき}) \\
i^\Phi(\Pi^{\Psi \cdot \Xi} C) & (\Psi \neq () \text{ かつ } B = j^{()}(\Pi^\Xi C) \text{ のとき}) \\
i^\Phi(\Pi^\Psi B) & (\text{それ以外のとき})
\end{cases}
$$

$$
\Pi_i^\Psi B := \mathrm{mk\_pi}(i, (), \Psi, B)
$$

この定義により，任意の $\Phi_1, \Phi_2, \Psi, B$ に対して第1のモノイド作用則が，また始点整合条件 $\underline{B} = i + |\Psi_1| + |\Psi_2|$ を満たす任意の $\Psi_1, \Psi_2, B$ に対して第2のモノイド作用則が，構文等号（$\equiv$）として厳密に成り立つ．

$$
i^{\Phi_1} \odot \mathrm{mk\_pi}(i + |\Phi_1|, \Phi_2, \Psi, B) \equiv \mathrm{mk\_pi}(i, \Phi_1 \cdot \Phi_2, \Psi, B), \qquad
\Pi_i^{\Psi_1 \cdot \Psi_2} B \equiv \Pi_i^{\Psi_1}\big(\Pi_{i + |\Psi_1|}^{\Psi_2} B\big)
$$

### 3.3 右シフト作用 $M^k$ とレベル引き上げ（依存弱化）$M^{[n]}_x$

整数 $k \in \mathbb{Z}$ による**右シフト作用** $M^k$ は，すべての座標（始点と変数）を一様に $+k$ 平行移動させる作用であり，テレスコープに対しても要素ごとに $\Phi^k := (A_0^k, \dots, A_{m-1}^k)$ と作用する．

$$
\begin{align*}
(i^\Phi x)^k &:= (i + k)^{\Phi^k}(x + k) &
(i^\Phi(N\ P))^k &:= (i + k)^{\Phi^k}(N^k\ P^k) \\
(i^\Phi \mathcal{U}_\ell)^k &:= (i + k)^{\Phi^k} \mathcal{U}_\ell &
(i^\Phi(\Pi^\Psi B))^k &:= (i + k)^{\Phi^k}(\Pi^{\Psi^k} B^k)
\end{align*}
$$

次に，閾値座標 $x \in \mathbb{D}$ と非負整数 $n \in \mathbb{N}$ に対し，始点およびすべての部分式の始点が $\ge x$ である式 $M$ について，座標 $x$ の位置に長さ $n$ の新しい変数区間を挿入する**レベル引き上げ（依存弱化）演算** $M^{[n]}_x$ を定義する（テレスコープにも同じ閾値 $x$ のまま要素ごとに $\Theta^{[n]}_x$ を適用する）．

$$
(i^\Theta y)^{[n]}_x := \begin{cases}
(i + n)^{\Theta^{[n]}_x} y & (y < x \text{ のとき}) \\
(i + n)^{\Theta^{[n]}_x} (y + n) & (x \le y \text{ のとき})
\end{cases}
$$

$$
\begin{align*}
(i^\Theta(P\ Q))^{[n]}_x &:= (i + n)^{\Theta^{[n]}_x}(P^{[n]}_x\ Q^{[n]}_x) \\
(i^\Theta \mathcal{U}_\ell)^{[n]}_x &:= (i + n)^{\Theta^{[n]}_x} \mathcal{U}_\ell \\
(i^\Theta(\Pi^\Psi B))^{[n]}_x &:= (i + n)^{\Theta^{[n]}_x}(\Pi^{\Psi^{[n]}_x} B^{[n]}_x)
\end{align*}
$$

始点 $x$ で整形式な式 $E$（自由変数はすべて $< x$，内部の束縛変数はすべて $\ge x$）に対して $E^{[n]}_x$ を計算すると，自由変数（$< x$）は1つも変化せず，内部の始点と束縛変数（$\ge x$）だけがすべて $+n$ シフトして区間 $[x, x+n)$ を飛び越えるため，始点 $x + n$ で整形式な弱化された式が得られる．

### 3.4 依存代入 $\mathrm{sub}$ と二項関数適用演算 $@$

始点 $x$ の式 $P$ を，座標 $x$ に束縛された変数へ代入して区間を1つ詰める**依存代入関数** $\mathrm{sub}(P, x, n, Q)$（ここで $n \in \mathbb{N}$ は $x + 1$ から $\underline{Q}$ までに積まれた外側束縛変数の個数，すなわち $\underline{Q} = x + 1 + n$）を以下で定義する．まず，テレスコープ $\Phi = (A_0, \dots, A_{m-1})$ に対する補助代入 $\mathrm{sub\_tele}(P, x, n, \Phi)$ は，要素を1つ進むごとにオフセット $n$ を $+1$ ずつ増やして適用する．

$$
\mathrm{sub\_tele}(P, x, n, ()) := (), \qquad
\mathrm{sub\_tele}(P, x, n, A\Phi') := \mathrm{sub}(P, x, n, A)\,\mathrm{sub\_tele}(P, x, n + 1, \Phi')
$$

これを用いて，$\Theta' := \mathrm{sub\_tele}(P, x, n, \Theta)$ とおくと $\mathrm{sub}(P, x, n, Q)$ は次の4式で与えられる．

$$
\mathrm{sub}(P, x, n, j^\Theta y) := \begin{cases}
(j - 1)^{\Theta'} y & (y < x \text{ のとき}) \\
(j - 1)^{\Theta'} \odot P^{[n + |\Theta|]}_x & (y = x \text{ のとき}) \\
(j - 1)^{\Theta'} (y - 1) & (y > x \text{ のとき})
\end{cases}
$$

$$
\begin{align*}
\mathrm{sub}(P, x, n, j^\Theta(M\ N)) &:= (j - 1)^{\Theta'}\big(\mathrm{sub}(P, x, n + |\Theta|, M)\ \mathrm{sub}(P, x, n + |\Theta|, N)\big) \\
\mathrm{sub}(P, x, n, j^\Theta \mathcal{U}_\ell) &:= (j - 1)^{\Theta'} \mathcal{U}_\ell \\
\mathrm{sub}(P, x, n, j^\Theta(\Pi^\Psi B)) &:= \mathrm{mk\_pi}\big(j - 1,\ \Theta',\ \mathrm{sub\_tele}(P, x, n + |\Theta|, \Psi),\ \mathrm{sub}(P, x, n + |\Theta| + |\Psi|, B)\big)
\end{align*}
$$

最後に，$|M| > 0$（すなわち $\overline{M} = A\Psi$）を満たす任意の式 $M$ と引数 $P$（$\underline{M} = \underline{P} = x$）に対する**関数適用演算** $M @ P$ を，4種のノードに対して一様に定義する．

$$
\begin{align*}
(x^{A\Psi} y) @ P &:= \mathrm{sub}(P, x, 0, (x + 1)^\Psi y) \\
(x^{A\Psi}(N\ Q)) @ P &:= \mathrm{sub}(P, x, 0, (x + 1)^\Psi(N\ Q)) \\
(x^{A\Psi} \mathcal{U}_\ell) @ P &:= \mathrm{sub}(P, x, 0, (x + 1)^\Psi \mathcal{U}_\ell) \\
(x^{A\Psi}(\Pi^\Xi B)) @ P &:= \mathrm{sub}(P, x, 0, (x + 1)^\Psi(\Pi^\Xi B))
\end{align*}
$$

## 4. 依存型体系 $\mathbf{V}^\Pi$ の型規則・計算規則とメタ性質

### 4.1 導入深さ保持型の環境 $\mathbf{Ctx}_i$

始点 $i \in \mathbb{D}$ における型環境 $\Gamma \in \mathbf{Ctx}_i$ は，$x < i$ なる有限個の座標 $x$ に対して**その変数 $x$ が導入された時点の型 $A_x$（したがって $\underline{A_x} = x$）**を割り当てる部分写像である（すべての座標で未定義 $\bot$ を返す深さ $i$ の空環境を $\emptyset_i \in \mathbf{Ctx}_i$ と書く）．

* **区間拡張 $(\Gamma, i^\Phi) \in \mathbf{Ctx}_{i + |\Phi|}$**：$\Phi = (A_0, \dots, A_{n-1})$ に対し，$\mathrm{dom}(\Gamma) \subseteq (-\infty, i)$ と区間 $[i, i+n)$ は互いに素であるため，シャドウイングを一切起こすことなく以下で拡張される．
  $$(\Gamma, i^\Phi)(x) := \begin{cases} \Gamma(x) & (x < i \text{ のとき}) \\ A_{x - i} & (i \le x < i + |\Phi| \text{ のとき}) \\ \bot & (x \ge i + |\Phi| \text{ のとき}) \end{cases}$$
* **空スロット拡張 $\mathrm{pad}_n(\Gamma) \in \mathbf{Ctx}_{i+n}$ と区間切り落とし $\Gamma|_{< j} \in \mathbf{Ctx}_j$**：$n \in \mathbb{N}$ に対し，区間 $[i, i+n)$ を未定義 $\bot$ のまま目標深さのみ $i+n$ へ引き上げた環境を $\mathrm{pad}_n(\Gamma)$ と定める．また $j \le i$ に対し，$x < j$ の割り当てのみを残し $x \ge j$ を $\bot$ とした制限環境を $\Gamma|_{< j}$ と定める．このとき $(\mathrm{pad}_n(\Gamma))|_{< i} = \Gamma$ および $(\Gamma, i^\Phi)|_{< i} = \Gamma$ が厳密に成り立つ．
* **深さ $j$ における型参照 $\mathrm{lookup\_at}(\Gamma, j, x)$**：$\Gamma \in \mathbf{Ctx}_j$，$x < j$ かつ $\Gamma(x) = A_x$ のとき，導入深さ $x$ から参照深さ $j$ へ引き上げ演算で弱化した型を返す．
  $$\mathrm{lookup\_at}(\Gamma, j, x) := (A_x)^{[j - x]}_x \qquad (x < j,\ \Gamma(x) = A_x)$$
* **環境へのシフト作用 $\Gamma^k \in \mathbf{Ctx}_{i+k}$**：$\Gamma^k(y) := (\Gamma(y - k))^k$ で定める．このとき $(\Gamma, i^\Phi)^k = (\Gamma^k, (i+k)^{\Phi^k})$ が厳密に成り立つ．

### 4.2 $\mathbf{V}^\Pi$ の相互帰納的推論規則

$\mathbf{V}^\Pi$ は以下の6種類の判断の相互帰納法として定義される（可述的な宇宙階層 $\mathcal{U}_0 : \mathcal{U}_1 : \mathcal{U}_2 : \dots$ の場合を示し，第 $\ell$ 宇宙レベルの計算には $\max(\ell_1, \ell_2)$ を用いる．なお $\mathcal{U}_0$ を非可述ソートとする変種 $\mathbf{V}^{\mathrm{CC}}$ では，`pi` 規則および `pi-cong` 規則の宇宙レベルを $\ell_B = 0$ のとき $0$，それ以外のとき $\max(\ell_\Psi, \ell_B)$ に置き換える）．

1. 環境の整形式性：$\vdash_i \Gamma \text{ ctx}$
2. 環境の定義的等式：$\vdash_i \Gamma = \Gamma' \text{ ctx}$
3. テレスコープの整形式性：$\Gamma \vdash_i \Phi \text{ tele} : \ell$
4. 項・型の型付け判断：$\Gamma \vdash_i M : T$（これを満たす $M$ の集合を $\mathbf{V}_i(\Gamma, T)$ と書く）
5. 項・型の定義的等式判断：$\Gamma \vdash_i M = N : T$
6. テレスコープの定義的等式：$\Gamma \vdash_i \Phi = \Phi' \text{ tele} : \ell$

**環境形成規則およびテレスコープ形成規則**

$$
\frac{}{\vdash_i \emptyset_i \text{ ctx}} \text{ c-emp} \qquad
\frac{\vdash_i \Gamma \text{ ctx} \quad n \in \mathbb{N}}{\vdash_{i+n} \mathrm{pad}_n(\Gamma) \text{ ctx}} \text{ c-pad} \qquad
\frac{\vdash_i \Gamma \text{ ctx} \quad \Gamma \vdash_i A : i^{()} \mathcal{U}_\ell}{\vdash_{i+1} (\Gamma, i^{(A)}) \text{ ctx}} \text{ c-ext}
$$

$$
\frac{\vdash_i \Gamma \text{ ctx}}{\Gamma \vdash_i () \text{ tele} : 0} \text{ t-nil} \qquad
\frac{\Gamma \vdash_i A : i^{()} \mathcal{U}_{\ell_1} \quad \Gamma, i^{(A)} \vdash_{i+1} \Phi' \text{ tele} : \ell_2}{\Gamma \vdash_i A\Phi' \text{ tele} : \max(\ell_1, \ell_2)} \text{ t-cons}
$$

`c-ext` の反復により，$\Gamma \vdash_i \Phi \text{ tele} : \ell$ ならば自動的に $\vdash_i \Gamma \text{ ctx}$ および $\vdash_{i+|\Phi|} (\Gamma, i^\Phi) \text{ ctx}$ が成り立つ．環境等式 $\vdash_i \Gamma = \Gamma' \text{ ctx}$ は `c-emp`・`c-pad`・`c-ext` に沿った成分ごとの型等式（$\vdash_i \Gamma = \Gamma' \text{ ctx}$ かつ $\Gamma \vdash_i A = A' : i^{()} \mathcal{U}_\ell$ から $\vdash_{i+1} (\Gamma, i^{(A)}) = (\Gamma', i^{(A')}) \text{ ctx}$）と同値関係として定義される．

**型付け規則（$\mathbf{V}_i(\Gamma, T)$ の構成規則）**

$$
\frac{\Gamma \vdash_i \Phi \text{ tele} : \ell \quad \mathrm{lookup\_at}((\Gamma, i^\Phi),\ i + |\Phi|,\ x) = T}{\Gamma \vdash_i i^\Phi x : \Pi_i^\Phi T} \text{ var}
$$

$$
\frac{\Gamma \vdash_i \Phi \text{ tele} : \ell \quad \Gamma, i^\Phi \vdash_{i+|\Phi|} M : \Pi_{i+|\Phi|}^{(A)} B \quad \Gamma, i^\Phi \vdash_{i+|\Phi|} P : A}{\Gamma \vdash_i i^\Phi(M\ P) : \Pi_i^\Phi\big(\mathrm{sub}(P,\ i + |\Phi|,\ 0,\ B)\big)} \text{ app}
$$

$$
\frac{\Gamma \vdash_i \Phi \text{ tele} : \ell_\Phi}{\Gamma \vdash_i i^\Phi \mathcal{U}_\ell : \Pi_i^\Phi\big((i + |\Phi|)^{()} \mathcal{U}_{\ell + 1}\big)} \text{ sort}
$$

$$
\frac{\Psi \neq () \quad \Gamma \vdash_i \Phi \text{ tele} : \ell_\Phi \quad \Gamma, i^\Phi \vdash_{i+|\Phi|} \Psi \text{ tele} : \ell_\Psi \quad (\Gamma, i^\Phi), (i+|\Phi|)^\Psi \vdash_{i+|\Phi|+|\Psi|} B : (i+|\Phi|+|\Psi|)^{()} \mathcal{U}_{\ell_B}}{\Gamma \vdash_i \mathrm{mk\_pi}(i, \Phi, \Psi, B) : \Pi_i^\Phi\big((i + |\Phi|)^{()} \mathcal{U}_{\max(\ell_\Psi, \ell_B)}\big)} \text{ pi}
$$

$$
\frac{\Gamma \vdash_i M : A \quad \Gamma \vdash_i A = B : i^{()} \mathcal{U}_\ell}{\Gamma \vdash_i M : B} \text{ conv} \qquad
\frac{\Gamma \vdash_i M : T \quad \vdash_i \Gamma = \Gamma' \text{ ctx}}{\Gamma' \vdash_i M : T} \text{ ctx-conv}
$$

**等式計算規則（$(\alpha)$ および $(\xi)$ は不要）**

反射律・対称律・推移律，型変換律（$\Gamma \vdash_i M = N : A$ かつ $\Gamma \vdash_i A = B : i^{()} \mathcal{U}_\ell$ ならば $\Gamma \vdash_i M = N : B$）および環境変換律（$\vdash_i \Gamma = \Gamma' \text{ ctx}$ に沿った等式判断・tele 判断の輸送），テレスコープおよび各ノードの合同規則に加え，計算の中核は単一の $(\beta)$ 規則のみで与えられる．なお `pi` については，コドメイン $B$ が型族適用から $\Pi$ 型へ簡約された際にも入れ子の非正規ノードを経由せず平坦化正規形を保つよう，`mk_pi` を介した合同規則 `pi-cong` を採用する．

$$
\frac{\Psi \neq () \quad \Gamma \vdash_i \Phi = \Phi' \text{ tele} : \ell_\Phi \quad \Gamma, i^\Phi \vdash_{i+|\Phi|} \Psi = \Psi' \text{ tele} : \ell_\Psi \quad (\Gamma, i^\Phi), (i+|\Phi|)^\Psi \vdash_{i+|\Phi|+|\Psi|} B = B' : (i+|\Phi|+|\Psi|)^{()} \mathcal{U}_{\ell_B}}{\Gamma \vdash_i \mathrm{mk\_pi}(i, \Phi, \Psi, B) = \mathrm{mk\_pi}(i, \Phi', \Psi', B') : \Pi_i^\Phi\big((i + |\Phi|)^{()} \mathcal{U}_{\max(\ell_\Psi, \ell_B)}\big)} \text{ pi-cong}
$$

$$
\frac{\Gamma \vdash_i \Phi \text{ tele} : \ell \quad \Gamma, i^\Phi \vdash_{i+|\Phi|} M : \Pi_{i+|\Phi|}^{(A)} B \quad \Gamma, i^\Phi \vdash_{i+|\Phi|} P : A \quad |M| > 0}{\Gamma \vdash_i i^\Phi(M\ P) = i^\Phi \odot (M @ P) : \Pi_i^\Phi\big(\mathrm{sub}(P,\ i + |\Phi|,\ 0,\ B)\big)} \ (\beta)
$$

抽象 `abs` が独立したノードではなく各ノードの先頭文脈 $i^\Phi$ に吸収されているため，各ノードの合同規則（`app`・`pi-cong` 等における先頭テレスコープ拡張下の合同）と $(\beta)$ だけで任意の深さの束縛内部にある redex を直接簡約でき，独立した $(\xi)$ 規則は不要となる．また束縛変数の座標が常に区間 $[i, i + |\Phi|)$ に正規化されているため，$(\alpha)$ 規則も不要となる．

### 4.3 基本メタ定理と具体例

$\mathbf{V}^\Pi$ は以下の基本的整合性を満たす．

1. **始点不変性と型整形式性（Type Validity）**：$\Gamma \vdash_i M : T$ ならば $\vdash_i \Gamma \text{ ctx}$ かつ $\underline{M} = \underline{T} = i$ であり，ある $\ell \in \mathbb{N}$ が存在して $\Gamma \vdash_i T : i^{()} \mathcal{U}_\ell$ が成り立つ．また $\Gamma \vdash_i M = N : T$ ならば $\underline{M} = \underline{N} = \underline{T} = i$ である．
2. **対角シフト同変性**：任意の $k \in \mathbb{Z}$ に対し，$\Gamma \vdash_i M : T \iff \Gamma^k \vdash_{i+k} M^k : T^k$，すなわち $\mathbf{V}_{i+k}(\Gamma^k, T^k) = (\mathbf{V}_i(\Gamma, T))^k$ が成り立つ．
3. **弱化・代入・型保存（Subject Reduction）**：
   * **依存弱化**：$|\Xi| = n$ かつ $\Delta \vdash_x \Xi \text{ tele} : \ell$ のとき，$(\Delta, x^\Upsilon) \vdash_{x+|\Upsilon|} P : T$ ならば $(\Delta, x^{\Xi \cdot \Upsilon^{[n]}_x}) \vdash_{x+n+|\Upsilon|} P^{[n]}_x : T^{[n]}_x$（同様に空スロット拡張についても，$\vdash_x \Delta \text{ ctx}$ のもとで $(\mathrm{pad}_n(\Delta), (x+n)^{\Upsilon^{[n]}_x}) \vdash_{x+n+|\Upsilon|} P^{[n]}_x : T^{[n]}_x$）が成り立つ．
   * **依存代入**：$\Delta \vdash_x P : A$ かつ $(\Delta, x^{A\Xi}) \vdash_{x+1+n} Q : T$（$|\Xi| = n$）ならば，$(\Delta, x^{\mathrm{sub\_tele}(P, x, 0, \Xi)}) \vdash_{x+n} \mathrm{sub}(P, x, n, Q) : \mathrm{sub}(P, x, n, T)$ が成り立つ（代入は定義的等式も同様に保存する）．
   * **適用と $(\beta)$ の型保存**：特に $|M| > 0$ のとき（$\Pi$ 型の単射性のもとで），$\Delta \vdash_x M : \Pi_x^{(A)} B$ かつ $\Delta \vdash_x P : A$ ならば $\Delta \vdash_x M @ P : \mathrm{sub}(P, x, 0, B)$ となり，$(\beta)$ 規則の両辺は同一の型をもつ．

**計算例（多相恒等関数と高階型族）**：基点 $0 \in \mathbb{D}$ を固定すると，
* 多相恒等関数 $\lambda(A : \mathcal{U}_0)\lambda(x : A). x$ は単一の `var` ノード $I_{\mathrm{poly}} := 0^{(0^{()} \mathcal{U}_0,\ 1^{()} 0)} 1$ で表され，空環境のもとで型 $0^{()}\big(\Pi^{(0^{()} \mathcal{U}_0,\ 1^{()} 0)} (2^{()} 0)\big)$ をもつ．自由型変数 $T := 0^{()}(-1)$ に適用すると，`sub_tele` が束縛型 $1^{()} 0$ 内の座標 $0$ を $T$ に置換しつつ座標を1つ詰め，$I_{\mathrm{poly}} @ T \equiv 0^{(T)} 0$（単相恒等関数）を返す．
* 高階型族 $\mathrm{Endo} := \lambda(A : \mathcal{U}_0).(A \to A)$ は単一の `pi` ノード $0^{(0^{()} \mathcal{U}_0)}\big(\Pi^{(1^{()} 0)} (2^{()} 0)\big)$ で表され，$\mathrm{Endo} @ T \equiv 0^{()}(\Pi^{(T)} (1^{()}(-1)))$（すなわち $T \to T$），さらに $\mathrm{Endo} @ (\mathrm{Endo} @ T)$ は $\mathrm{mk\_pi}$ の平坦化により $0^{()}\big(\Pi^{(0^{()}(\Pi^{(T)} 1^{()}(-1)),\ 1^{()}(-1))} (2^{()}(-1))\big)$（すなわち $(T \to T) \to T \to T$）へと直接簡約される．

## 5. 束縛深さのモード理論 $\mathcal{M}_{\mathbb{D}}$ と Multimodal 拡張

### 5.1 厳密2-圏 $\mathcal{M}_{\mathbb{D}}$ の定義

共変前層トポス $\mathbf{Set}^{(\mathbb{D}, \le)}$（深さ $i \le j$ に沿って弱化で遷移する型の空間）と集合圏 $\mathbf{Set}$ の間の随伴列 $\mathrm{colim}_{\mathbb{D}} \dashv \Delta \dashv \lim_{\mathbb{D}}$，および $\mathbb{Z}$ の平行移動作用から，Multimodal Type Theory (MTT) のモード理論 $\mathcal{M}_{\mathbb{D}}$ が以下のように定まる（1-射の向きは意味論的な右随伴関手＝様相型構成子の向きに合わせる）．

**0-射（Modes）**
* **$\mathbf{g}$（大域モード）**：束縛深さに依存しない閉じた対象・純粋データのモード（意味論：$\mathbf{Set}$）．
* **$\mathbf{d}$（深さモード）**：束縛深さ $i \in \mathbb{D}$ に添字づけられた $\mathbf{V}^\Pi$ のモード（意味論：$\mathbf{Set}^{(\mathbb{D}, \le)}$）．

**1-射（Modalities）**

| モダリティ $\mu$ | モード間の型 | 意味論（右随伴関手） | 左随伴（文脈ロック $-\,.\,\{\mu\}$） | 型理論的な意味 |
| :--- | :--- | :--- | :--- | :--- |
| $\mathsf{sh}_k$ ($k \in \mathbb{Z}$) | $\mathbf{d} \to \mathbf{d}$ | $(R_k A)(i) = A(i + k)$ | $(L_k \Gamma)(i) = \Gamma(i - k)$ | 深さ座標の $+k$ 平行移動 |
| $\mathsf{fresh}_n := \mathsf{sh}_{-n}$ | $\mathbf{d} \to \mathbf{d}$ | $A(i - n)$ ($n \in \mathbb{N}$) | $\Gamma(i + n)$ | 直近 $n$ 個の束縛変数 $[i-n, i)$ への非依存性 |
| $\mathsf{next}_n := \mathsf{sh}_{+n}$ | $\mathbf{d} \to \mathbf{d}$ | $A(i + n)$ ($n \in \mathbb{N}$) | $\Gamma(i - n)$ | $n$ 段深い将来スコープの先読み |
| $\triangle$ | $\mathbf{g} \to \mathbf{d}$ | $(\Delta S)(i) = S$ | $\mathrm{colim}_{i \in \mathbb{D}} \Gamma(i)$ | 変数を一切含み得ない純粋データの埋め込み |
| $\mathsf{glob}$ | $\mathbf{d} \to \mathbf{g}$ | $\lim_{i \in \mathbb{D}} A(i)$ | $(\Delta \Gamma_0)(i) = \Gamma_0$ | 全深さで一様な完全閉項（コンビネータ）の抽出 |
| $\Box := \triangle \circ \mathsf{glob}$ | $\mathbf{d} \to \mathbf{d}$ | 定数化された大域切断 | $\Delta(\mathrm{colim}_{\mathbb{D}} \Gamma)$ | 任意の深さにゼロコスト配置可能な閉項コモナド |

半順序 $(\mathbb{D}, \le)$ は空でなく有向（任意の $i, j$ に上界が存在）であるため，有向余極限 $\mathrm{colim}_{\mathbb{D}}$ はすべての有限極限（終対象と引き戻し）を厳密に保存し，$\mathsf{sh}_k$・$\triangle$・$\mathsf{glob}$ はすべて有限極限保存左随伴をもつ正当な Dependent Right Adjoint (DRA) モダリティとなる．なお素の前層トポス $\mathbf{Set}^{(\mathbb{D}, \le)}$ 自体は特定座標で分岐する一般の前層も含むが，構文的に定義可能な対象（弱化と右シフトが $((E)^{[n]}_i)^k \equiv (E^k)^{[n]}_{i+k}$ として可換な $\mathbb{Z}$-同変前層）上では平行移動同変性が厳密に保たれ，特に $\lim_{i \in \mathbb{D}} A(i)$ は $i \to -\infty$ まで遡って整合的な閉項族のみを残すため，いかなる自由変数も自動的に篩い落とされる．

**1-射の合成則と 2-射（Natural Transformations）**

1. **群律とシフト不変性（厳密等号と可逆 2-射）**：
   $$\mathsf{sh}_0 = \mathrm{id}_{\mathbf{d}}, \qquad \mathsf{sh}_k \circ \mathsf{sh}_m = \mathsf{sh}_{k+m}, \qquad \mathsf{sh}_k \circ \triangle = \triangle, \qquad \eta_{\triangle} : \mathrm{id}_{\mathbf{g}} \xrightarrow{\sim} \mathsf{glob} \circ \triangle, \qquad \sigma_k : \mathsf{glob} \circ \mathsf{sh}_k \xrightarrow{\sim} \mathsf{glob}$$
   これより $\mathsf{sh}_k \circ \Box = \Box \cong \Box \circ \mathsf{sh}_k$ が成り立つ．
2. **順序から誘導される弱化 2-射 $\mathsf{wk}_{m \le k} : \mathsf{sh}_m \Longrightarrow \mathsf{sh}_k$（$m \le k \in \mathbb{Z}$）**：
   $(\mathbb{D}, \le)$ の順序から一意に誘導され，特に $n \in \mathbb{N}$ に対して未来への弱化単位 $\eta_n := \mathsf{wk}_{0 \le n} : \mathrm{id}_{\mathbf{d}} \Rightarrow \mathsf{next}_n$ と，freshness 除去余単位 $\varepsilon_n := \mathsf{wk}_{-n \le 0} : \mathsf{fresh}_n \Rightarrow \mathrm{id}_{\mathbf{d}}$ を与える．構文上はいずれも引き上げ演算 $(\_)^{[n]}_x$ として実現される．
3. **べき等 S4 コモナド構造**：内部随伴 $\triangle \dashv \mathsf{glob}$ から余単位 $\varepsilon_{\Box} : \Box \Rightarrow \mathrm{id}_{\mathbf{d}}$ と可逆な余乗法 $\delta_{\Box} : \Box \xrightarrow{\sim} \Box \circ \Box$ が得られ，定数性より $\mathsf{wk}_{m \le k} \star \mathrm{id}_{\triangle} = \mathrm{id}_{\triangle}$ が成り立つ（$\triangle S$ や $\Box A$ の上では弱化が恒等射に潰れる）．

### 5.2 外層 MTT の様相規則と1階座標構文 $\mathbf{V}^\Pi$ への内在化

$\mathcal{M}_{\mathbb{D}}$ の様相構造は，① ステージ座標 $i \in \mathbb{D}$ の外側に論理文脈をもつ**外層 MTT** と，② すべての束縛が直接座標区間 $[i, i+|\Phi|)$ を消費し `abs` も束縛変数名も持たない**内層1階構文 $\mathbf{V}^\Pi$** の2つのレベルで以下のように定式化・接続される．

**外層 MTT の完全な依存様相規則**

任意のモダリティ $\mu : p \to q, \nu : q \to r$ と 2-射 $\alpha : \mu \Rightarrow \mu'$ に対し，ロック付き文脈 $\Gamma.\{\mu\}$ と様相型 $\langle \mu \mid A \rangle$ は以下の標準 MTT 規則に従う（ここで右随伴の 2-射 $\alpha : \mu \Rightarrow \mu'$ はメイト対応により逆向きの文脈置換 $\mathsf{lock}_\alpha : \Gamma.\{\mu'\} \to \Gamma.\{\mu\}$ を誘導し，$\mathsf{locks}(\Gamma_2)$ は $\Gamma_2$ 内の全ロックの合成を表す）．

$$
\frac{\alpha : \mu \Rightarrow \mathsf{locks}(\Gamma_2)}{\Gamma_1,\ x :^\mu A,\ \Gamma_2 \vdash x^\alpha : A[\mathsf{lock}_\alpha]} \text{ m-var} \qquad
\frac{\Gamma.\{\mu\} \vdash A \text{ type } @\, p}{\Gamma \vdash \langle \mu \mid A \rangle \text{ type } @\, q} \text{ m-form} \qquad
\frac{\Gamma.\{\mu\} \vdash M : A \ @\, p}{\Gamma \vdash \mathsf{mod}_\mu(M) : \langle \mu \mid A \rangle \ @\, q} \text{ m-intro}
$$

$$
\frac{\Gamma,\ z :^\nu \langle \mu \mid A \rangle \vdash B \text{ type } @\, r \quad \Gamma.\{\nu\} \vdash M : \langle \mu \mid A \rangle \ @\, q \quad \Gamma,\ x :^{\nu \circ \mu} A \vdash N : B[\mathsf{mod}_\mu(x)/z] \ @\, r}{\Gamma \vdash \mathsf{let}_\nu\ \mathsf{mod}_\mu(x) = M\ \mathsf{in}\ N : B[M/z] \ @\, r} \text{ m-elim}
$$

$$
\frac{\alpha : \mu \Rightarrow \mu' \quad \Gamma \vdash M : \langle \mu \mid A \rangle \ @\, q}{\Gamma \vdash \mathsf{coe}_\alpha(M) : \langle \mu' \mid A[\mathsf{lock}_\alpha] \rangle \ @\, q} \text{ m-coe}
$$

計算規則は $\mathsf{let}_\nu\ \mathsf{mod}_\mu(x) = \mathsf{mod}_\mu(M_0)\ \mathsf{in}\ N = N[M_0/x]$ および $\mathsf{coe}_\alpha(\mathsf{mod}_\mu(M_0)) = \mathsf{mod}_{\mu'}(M_0[\mathsf{lock}_\alpha])$ で与えられる（なお全 1-射が DRA モダリティであるため，束縛変数を用いない Fitch-style の射影除去 $\Gamma \vdash M : \langle \mu \mid A \rangle \implies \Gamma.\{\mu\} \vdash \mathsf{open}_\mu(M) : A$ とも同値になる）．

**1階座標構文 $\mathbf{V}^\Pi$ への内在化の構造**

外層 MTT では論理文脈の変数 $x :^\mu A$ が座標 $i \in \mathbb{D}$ を消費しないため $\mathsf{sh}_{-n}$ と $\mathsf{sh}_{+n}$ がロックとしても可逆になる．一方，内層の1階構文 $\mathbf{V}^\Pi$ ではすべての変数束縛が座標環境 $\Gamma \in \mathbf{Ctx}_i$ 上の区間 $[i, i+|\Phi|)$ にゲージ固定されている（切り落とした座標区間 $[i-n, i)$ の変数を保持したまま同座標で新規束縛を行うと座標衝突が生じるため，切り落とした変数を後から復活させることはしない）．そのため内層では名前付き `let mod` を導入せず，4.1 節の環境操作と構文演算のみによって `abs` なしのまま以下のように内在化する：

* **直近非依存性と未来弱化**：座標環境上の区間切り落とし $\Gamma|_{< i-n} \in \mathbf{Ctx}_{i-n}$ と空スロット拡張 $\mathrm{pad}_n(\Gamma) \in \mathbf{Ctx}_{i+n}$ に対応する（$\mathbf{Ctx}$ 上では $(\mathrm{pad}_n(\Gamma))|_{< i} = \Gamma$ と弱化射 $\Gamma \to \mathrm{pad}_n(\Gamma|_{< i-n})$ によるコモナド・モナド対をなす）．$\Gamma|_{< i-n}$ で型付けされた式を深さ $i$ へ埋め込む $\varepsilon_n$，および深さ $i$ の式を $\mathrm{pad}_n(\Gamma)$ へ送る $\eta_n$ は，ともに引き上げ演算 $(\_)^{[n]}_{i-n}$・$(\_)^{[n]}_i$ へ直接還元される．
* **大域閉項の配置（拡張体系 $\mathbf{V}^\Pi_{\Box}$）**：大域モード $\mathbf{g}$ の閉項（空環境 $\emptyset_{d_0}$ で導出されるシフト同変軌道）を深さ $i$ にゼロコスト配置する第5の `abs` なしノード $\mathsf{unbox}_i^\Phi(C)$ として直接表現する（次節 5.3.3）．

### 5.3 各モダリティと $\Pi$・`app`・`@` の相互作用（$(\eta)$ 規則とゼロコスト弱化）

$\mathbf{V}^\Pi$ における関数構造である $\Pi$ と `app`/`@` は，$\mathcal{M}_{\mathbb{D}}$ のモダリティと以下のように結びつく．

1. **非依存関数型 $A \to B$ の様相分解とレトラクション**：
   深さ $i$ の型 $\Gamma \vdash_i A : i^{()} \mathcal{U}_{\ell_1},\ \Gamma \vdash_i B : i^{()} \mathcal{U}_{\ell_2}$ に対し，拡張環境 $(\Gamma, i^{(A)}) \in \mathbf{Ctx}_{i+1}$ の切り落とし $(\Gamma, i^{(A)})|_{< i} = \Gamma$ 上で $B$ はすでに整形式であるため，$\varepsilon_1$（引き上げ $(\_)^{[1]}_i$）によって深さ $i+1$ へ埋め込まれる．すなわち単純関数型は $(A \to_i B) := \Pi_i^{(A)}(B^{[1]}_i)$（外層記法では $\Pi_i^{(A)}(\mathsf{coe}_{\varepsilon_1}(\mathsf{mod}_{\mathsf{fresh}_1}(B)))$）と表される．任意の項 $P$ と始点 $i$ で整形式な正規式 $E_0$ に対して消去則
   $$\mathrm{sub}\big(P,\ i,\ 0,\ E_0^{[1]}_i\big) \equiv E_0$$
   が成り立つため，$M : A \to_i B$ を `app` で $P : A$ に適用した結果型は自動的に $B$ に簡約される．
2. **依存 $\Pi$ 型に対する $(\eta)$ 規則の内在化**：
   深さ $i$ の依存関数 $M_0 : \Pi_i^{(A)} B$ を深さ $i + 1$ へ $\varepsilon_1$ で弱化した $M_0^{[1]}_i : \Pi_{i+1}^{(A^{[1]}_i)}(B^{[1]}_i)$（多引数平坦化された $\Pi$ 型に対しても $(\Pi_i^{(A)} B)^{[1]}_i \equiv \Pi_{i+1}^{(A^{[1]}_i)}(B^{[1]}_i)$ が成立）を，束縛変数 $(i+1)^{()} i : A^{[1]}_i$ に適用すると，コドメイン型について
   $$\mathrm{sub}\big((i+1)^{()} i,\; i + 1,\; 0,\; B^{[1]}_i\big) \equiv B$$
   が恒等的に成立する．これにより，メタ言語での自由変数非出現チェック（$i \notin FV(M)$）を一切使わずに，単一の `app` ノードを用いて依存 $(\eta)$ 等式を型安全に定式化できる：
   $$\frac{\Gamma \vdash_i M_0 : \Pi_i^{(A)} B}{\Gamma \vdash_i i^{(A)}\big(M_0^{[1]}_i\ (i+1)^{()} i\big) = M_0 : \Pi_i^{(A)} B} \ (\eta)$$
   なお $|M_0| > 0$ のときはこの等式は既存の $(\beta)$ 規則と合同規則から自動的に導出され，$|M_0| = 0$（変数や中立な `app`）のときに固有の関数外延性を与える．
3. **$\Box$ によるゼロコスト弱化と内層拡張 $\mathbf{V}^\Pi_{\Box}$ の2種類の関数適用**：
   * 外層 MTT において $\Box$ は依存積に対し一方向の K 射
     $$\big\langle \Box \;\big|\; \Pi (a : A).\ B(a) \big\rangle \;\longrightarrow\; \Pi \big(x : \langle \Box \mid A \rangle\big).\ \big(\mathsf{let}_{\mathrm{id}}\ \mathsf{mod}_{\Box}(a) = x\ \mathsf{in}\ \langle \Box \mid B(a) \rangle\big)$$
     （DRA の射影記法では $\Pi(x : \langle \Box \mid A \rangle).\ \langle \Box \mid B(\mathsf{open}_{\Box}(x)) \rangle$）のみを持ち，逆は一般には成り立たない（左辺は将来スコープの開いた変数も受け取れる Kripke 関数であるのに対し，右辺は閉項しか受け取れないメタ関数であるため．なおドメインが離散型 $\triangle S$ のときは前層意味論 $\mathbf{Set}^{(\mathbb{D}, \le)}$ において同型となり，構文側では $\triangle$ の crisp 除去規則を追加することで逆射も構成できる）．
   * 内層1階構文に，固定基点 $d_0 \in \mathbb{D}$ の空環境で型付けされた閉項 $\emptyset_{d_0} \vdash_{d_0} C : T_0$ を深さ $i$・先頭テレスコープ $\Phi$ のもとに配置する第5の `abs` なしノード $\mathsf{unbox}_i^\Phi(C)$（始点 $i$，長さ $|\mathsf{unbox}_i^\Phi(C)| := |\Phi| + |C|$）を導入した拡張体系 $\mathbf{V}^\Pi_{\Box}$ では，連結・シフト・引き上げ・代入がすべて $C$ の内部木を一切走査せず $O(1)$ で通過する：
     $$i^{\Phi_1} \odot \mathsf{unbox}_j^{\Phi_2}(C) := \mathsf{unbox}_i^{\Phi_1 \cdot \Phi_2}(C), \qquad \big(\mathsf{unbox}_i^\Phi(C)\big)^k := \mathsf{unbox}_{i+k}^{\Phi^k}(C)$$
     $$\big(\mathsf{unbox}_i^\Theta(C)\big)^{[n]}_x := \mathsf{unbox}_{i+n}^{\Theta^{[n]}_x}(C), \qquad \mathrm{sub}(P, x, n, \mathsf{unbox}_j^\Theta(C)) := \mathsf{unbox}_{j-1}^{\Theta'}(C)$$
     また $|\Phi| + |C| > 0$ のときの二項関数適用 $@$ は，外側束縛の消化・閉項同士の定数畳み込み・開いた引数へのオンデマンド展開の3分岐で完結する：
     $$\begin{aligned}
     \mathsf{unbox}_x^{A\Psi}(C) @ P &:= \mathsf{unbox}_x^{\mathrm{sub\_tele}(P, x, 0, \Psi)}(C) \\
     \mathsf{unbox}_x^{()}(C) @ \mathsf{unbox}_x^{()}(P_0) &:= \mathsf{unbox}_x^{()}(C @ P_0) \qquad (|C| > 0) \\
     \mathsf{unbox}_x^{()}(C) @ P &:= C^{x - d_0} @ P \qquad (|C| > 0,\ P \text{ が上記以外の一般項})
     \end{aligned}$$
     型付け規則と展開等式は以下で与えられ，閉項同士の事前計算と開いた項への Kripke 適用の双方が阻害なく進行する：
     $$\frac{\emptyset_{d_0} \vdash_{d_0} C : T_0 \quad \Gamma \vdash_i \Phi \text{ tele} : \ell}{\Gamma \vdash_i \mathsf{unbox}_i^\Phi(C) : \Pi_i^\Phi\big(T_0^{\, (i + |\Phi|) - d_0}\big)} \text{ unbox} \qquad \frac{\emptyset_{d_0} \vdash_{d_0} C : T_0 \quad \Gamma \vdash_i \Phi \text{ tele} : \ell}{\Gamma \vdash_i \mathsf{unbox}_i^\Phi(C) = i^\Phi \odot C^{\, (i + |\Phi|) - d_0} : \Pi_i^\Phi\big(T_0^{\, (i + |\Phi|) - d_0}\big)} \ (\text{unbox-}\varepsilon)$$
4. **なぜ束縛自体はモダリティではなく内部の $\Pi$ 型なのか**：
   5.1 節の基底圏 $(\mathbb{D}, \le)$ は区間挿入に沿った一意の順序射のみをもつため，平行移動 $E_1(i) = i+1$ は圏同型となり，$E_1^*$ は空スロット先読みモダリティ $\mathsf{next}_1$ を与えるが，個々の変数の識別や代入は表現しない．一方，基点 $d_0 \in \mathbb{D}$ から測った有限区間 $[d_0, d_0 + n)$（$n \in \mathbb{N}$）と単射リネーミングの圏 $\mathcal{I}$ へ基底圏を精緻化すると，右端へ新変数を1つ足す関手 $E_1(n) = n+1$ の前合成 $E_1^* : \mathbf{Set}^{\mathcal{I}} \to \mathbf{Set}^{\mathcal{I}}$ はもはや可逆ではなく，随伴列 $(E_1)_! \dashv E_1^* \dashv (E_1)_*$ をもつ．右側の $(E_1)_*$ は $E_1^*$ が全極限を保存するため正当な DRA モダリティ（新名量化モダリティ：単射リネーミングでのみ除去可能で，一般項の `app` では除去不可）になるが，左側の左 Kan 拡張 $(E_1)_!$ は終対象を保存せず $((E_1)_! 1)(m) \cong [d_0, d_0 + m)$（変数集合の前層 $\mathrm{Var}$）になる．さらに一般項の代入（対角コントラクション）を許し，かつ束縛変数の型 $A$ ごとに後続文脈が依存する $\mathbf{V}^\Pi$ の文脈圏 $\mathbf{Ctx}$ においては，変数束縛は特定の型 $A$ に依存する射影 $p_A : (\Gamma, i^{(A)}) \to \Gamma$ の右随伴であり，型に依らない単一の文脈ロック関手にはなり得ない．このため，平行移動・弱化・閉項性を司る外層モダリティ $\mathcal{M}_{\mathbb{D}}$ と，型付き束縛とコントラクション（`app`/`sub`）を許す fibrant 宇宙内部の依存積 $\Pi_i^{(A)} B$ は本質的に役割が分離される．

## 6. Nominal Sets・Parametricity・帰納型なしのデータ符号化との関係

### 6.1 変数束縛の対称性スペクトラムとゲージ固定

本体系は，変数空間の構造公開度と対称変換群の観点から PHOAS（完全パラメトリシティ）と Nominal Sets（名目集合論）の中間に位置する．

| 観点 | 完全 Parametricity (PHOAS) | Nominal Sets (列束縛体系 $\lambda^*$) | Ordered Torsor $\mathbb{D}$ ($\mathbf{V}^\Pi + \mathcal{M}_{\mathbb{D}}$) |
| :--- | :--- | :--- | :--- |
| 変数空間に公開される構造 | なし（抽象型 $\forall V : \mathsf{Type}$） | 等値判定 $(=)$ のみ（無順序集合 $\mathbb{A}$） | 順序と相対差 $(<, +\,k, -)$（$\mathbb{Z}$-torsor） |
| 許容される対称変換 | 任意の型間関係 $R \subseteq V_1 \times V_2$ | 有限置換群 $\mathrm{Sym}_{\mathrm{fin}}(\mathbb{A})$ と単射 | 平行移動群 $\mathbb{Z}$ と順序保存区間単射 |
| 一階構文木と直接代入 | 不可（メタ関数 `V -> Term V`） | 可能 | 可能（一階の `sub` と `@` が動作） |
| $\alpha$ 同値とモダリティ整合性 | メタ関数同値に吸収 | $\alpha$ 商が不可欠；$\pi_0(\mathbb{A}^2) = 2 \neq 1$ | **構文等号 `=` に一致；有向性より $\mathrm{colim}_{\mathbb{D}}$ が有限極限を厳密保存** |

特に無順序な Nominal Sets（圏 $\mathbf{Nom}$）では $\mathbb{A} \times \mathbb{A}$ が対角と非対角の2軌道に分かれるため定数埋め込み $\Delta$ の左随伴 $\pi_0$ が直積を保存せず，MTT モダリティ化の障害となるが，$\mathbb{D}$ では全順序によるゲージ固定のおかげで $(\mathbb{D}, \le)$ が有向圏となり，$\mathrm{colim}_{\mathbb{D}}$ が全有限極限を保存してこの障害が解消されている．

### 6.2 Torsor パラメトリシティ（シフト同変性の Free Theorem）

メタ理論（または $\mathbb{D}$ を非 fibrant な外層ソートとして量化できる2層型理論）において，$\mathbb{D}$ 上の二項関係 $R_k(\iota, \iota') \iff (\iota' = \iota + k)$ は，$\mathbb{D}$ のすべての公開演算（平行移動・相対差・順序）を保存する torsor 準同型関係である．$R_k$ を $\Lambda^\Pi$ の構造に沿って帰納的に持ち上げた論理関係 $\llbracket \Lambda^\Pi \rrbracket_{R_k}$ は $(M, M') \in \llbracket \Lambda^\Pi \rrbracket_{R_k} \iff M' = M^k$ と一致する．したがって，外層で全深さにわたり一様に定義された閉項族 $f : \forall (\iota : \mathbb{D}). A(\iota)$（内部化された $\mathsf{glob}$ モダリティの構文的要素に対応）に対する Reynolds の関係的パラメトリシティ（Free Theorem）として，シフト同変性 $(f(\iota))^k = f(\iota + k)$ が直ちに導かれる（これにより，5.1 節の前層モデル $\mathbf{Set}^{(\mathbb{D}, \le)}$ の中でも構文的に定義可能な対象はすべて自動的に $\mathbb{Z}$-同変部分圏に属する）．

### 6.3 帰納型（`Inductive`）を用いないデータ構成と帰納法回復の境界

最後に，再帰的帰納型をプリミティブとして持たない非可述変種 $\mathbf{V}^{\mathrm{CC}} + \mathcal{M}_{\mathbb{D}}$（4.2 節の通り $\mathcal{U}_0$ を非可述計算ソートとし，さらに必要に応じて非可述命題ソート $\Omega$ を区別する設定）において，純粋な $\Pi$ 型だけでどこまでデータ型と帰納法を構成できるかは，型ごとに以下の明確な階層をなす．

1. **自然数 `Nat`（追加公理なしでの命題帰納法回復 vs $\mathcal{U}_0$ 小依存除去 vs 上位宇宙への大除去）**：
   * 非可述計算ソート $\mathcal{U}_0$ 上で定義した Church 自然数 $\mathsf{CNat} := \Pi (X : \mathcal{U}_0).\ X \to (X \to X) \to X : \mathcal{U}_0$ 単体では反復計算のみが得られ，依存帰納法は導出できない（Geuvers の定理．なお可述な $\mathcal{U}_0$ では $\mathsf{CNat} : \mathcal{U}_1$ となり後述の自己適用 $n\ \mathsf{CNat}$ 自体が型付け不能になるため，$\mathcal{U}_0$ の非可述性が前提となる）．
   * 非可述命題ソート $\Omega$（または非可述 $\mathcal{U}_0$）上で単項帰納条件 $\mathsf{is\_Nat}(n) := \Pi (P : \mathsf{CNat} \to \Omega).\ P\ \mathsf{zero} \to (\Pi m.\ P\ m \to P(\mathsf{succ}\ m)) \to P\ n$ を純粋な $\Pi$ 型として定義し，連言も非可述 $\Pi$ 型で符号化すれば，**追加公理を一切置かずに** $\Omega$ 値述語 $Q : \mathsf{CNat} \to \Omega$ に対する強化帰納法（$\Pi n.\ \mathsf{is\_Nat}(n) \to Q\ n$）が回復でき，さらに閉項 `CNat`, `zero`, `succ` を $\mathbf{V}^\Pi_{\Box}$ の `unbox` に入れることで全深さにゼロコスト配置できる．
   * 非可述計算ソート内の型族 $P : \mathsf{CNat} \to \mathcal{U}_0$ への**小依存除去（small dependent elimination）**を得るには，$\mathcal{M}_{\mathbb{D}}$（深さに関するパラメトリシティ）とは独立に，計算型への輸送（transport）を許す内包的等号 $\mathrm{Id}$（下記3）と，非可述 $\mathcal{U}_0$ 上の型値二項パラメトリシティ（グラフ関係 $R(k, x) := \mathrm{Id}_X(k\ X\ z\ s,\ x)$ から反射等式 $\mathrm{Id}_{\mathsf{CNat}}(n\ \mathsf{CNat}\ \mathsf{zero}\ \mathsf{succ},\ n)$ を導く原理）が必要となる．ただし量化変数 $X$ は $\mathcal{U}_0$ のみを動くため，上位宇宙 $P : \mathsf{CNat} \to \mathcal{U}_\ell$（$\ell \ge 1$，型自身を計算する本来の大除去）はこの符号化からは導出できない．
2. **依存対 $\Sigma(A, B)$（第2射影におけるパラメトリシティの本質性）**：
   * 非可述計算ソート $\mathcal{U}_0$ 内の $A : \mathcal{U}_0,\ B : A \to \mathcal{U}_0$ に対する Church 符号化 $\mathsf{CSig}(A, B) := \Pi (X : \mathcal{U}_0).\ (\Pi (a : A).\ B(a) \to X) \to X : \mathcal{U}_0$ では，対構成 $\mathsf{cpair}$ と第1射影 $\mathsf{cfst}$ は素の $\Pi$ 型のみで定義できるが，第2射影 $\mathsf{csnd}(p) : B(\mathsf{cfst}\ p)$ は結果型が $p$ に依存するため素の CC では構成できない．
   * 内包的等号 $\mathrm{Id}$ と非可述 $\mathcal{U}_0$ 上の型値二項パラメトリシティのもとでは，反射補題 $\mathrm{Id}_{\mathsf{CSig}}(p\ \mathsf{CSig}\ \mathsf{cpair},\ p)$ を経て **$\mathcal{U}_0$ 値型族への小依存除去**が導出され，動機を $P(q) := B(\mathsf{cfst}\ q) : \mathcal{U}_0$ ととることで依存第2射影 $\mathsf{csnd}$ が完全に復元される（同様の手法は $A : \mathcal{U}_0,\ B : A \to \mathcal{U}_0$ に対する多項式関手の W 型 $W(A, B) : \mathcal{U}_0$ の $\mathcal{U}_0$ 値小依存除去にもそのまま拡張されるが，上位宇宙 $\mathcal{U}_\ell$（$\ell \ge 1$）への大除去は同様に範囲外となる）．
3. **内包的 Identity Type $\mathrm{Id}_A(x, y)$（$\Pi$ 符号化の本質的限界）**：
   * 上記 1・2 のパラメトリシティによる計算型への小依存除去自体が輸送可能な内包的等号を前提としており，$\mathrm{Id}_A(x, y)$ 自身は $\Pi$ 型へ還元できない．実際，ライプニッツ等号 $\mathsf{Eq}(x, y) := \Pi (P : A \to \Omega).\ P\ x \to P\ y$ は $\Omega$ 内の非依存等式推論には使えるが，計算型へのデータ輸送（大除去）と証明項自身に依存する $J$ 規則を欠く．
   * 定義上の証明無関係ソート（`SProp`）に移せば純粋な $\Pi$ 型だけで `SProp` 値述語に対する依存 $J$ 規則と定義上の計算則 $J_\beta$ は成立するものの，計算宇宙 $\mathcal{U}_\ell$ への輸送は依然として不可能であり，$\mathcal{U}_\ell$ 側へ移すと宇宙レベルの上昇（可述の場合）または $J_\beta$ の命題的等号への弱体化が避けられない．したがって，完全な内包的 Identity Type だけは $\Pi$ 符号化に還元せず $\mathbf{V}^\Pi$ のプリミティブ構成子として直接導入するのが本質的である．
