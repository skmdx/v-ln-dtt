# 区間束縛依存型理論の de Bruijn index 版 $\mathbf{V}^\Pi_{\mathrm{idx}}$ とスコープのモード理論 $\mathcal{M}_{\mathbb{N}}$

佐藤雅彦・中野圭介「$\lambda$ 計算の代数と幾何」（TPP 2024）の `abs` なし・$\alpha$ 同値なし・$(\xi)$ 規則なしの設計原理およびその依存型拡張 $\mathbf{V}^\Pi + \mathcal{M}_{\mathbb{D}}$（`modal_dependent_v_type_theory.md`）と双対をなす体系として，変数座標を **de Bruijn index**（内側の直近束縛から外側へ向かって数える相対距離）に改めた依存型理論 $\mathbf{V}^\Pi_{\mathrm{idx}}$ と，そのスコープ構造を捉える Multimodal Type Theory (MTT) のモード理論 $\mathcal{M}_{\mathbb{N}}$ を定式化した自己完結的な理論仕様書である．

## 1. 理論の背景と Level 版との双対性

de Bruijn level を用いた $\mathbf{V}^\Pi + \mathcal{M}_{\mathbb{D}}$ では，木の根（外側）を基準とする絶対座標空間として「原点をもたない順序付き $\mathbb{Z}$-torsor $\mathbb{D}$」を採用した．これにより束縛を潜っても外側の自由変数と型環境が揺れない一方，各構文ノードが始点ラベル $i \in \mathbb{D}$ を保持する必要があり，閉項（コンビネータ）であっても配置される深さごとに内部座標が変動するため，ゼロコスト配置には大域モダリティ $\Box$（`unbox`）が不可欠であった．

これに対し，各ノードの直近束縛変数を常に局所原点 $0 \in \mathbb{N}$ とする **de Bruijn index** を採用した本体系 $\mathbf{V}^\Pi_{\mathrm{idx}} + \mathcal{M}_{\mathbb{N}}$ は，以下の特徴をもつ．

1. **始点ラベルの完全消去と `abs` なし構文の維持**：すべての構文ノードから始点ラベル $i \in \mathbb{D}$ が消え，先頭に $\lambda$ テレスコープ $\Phi$ のみを伴う基本4種のノード（`${}^\Phi y$`・`${}^\Phi(M\ P)$`・`${}^\Phi \mathcal{U}_\ell$`・`${}^\Phi(\Pi^\Psi B)$`，および走査回避拡張 $\mathbf{V}^\Pi_{\mathrm{idx},\Box}$ における `$\mathsf{unbox}^\Phi(C)$`）だけで項・型・高階型族が表現される．
2. **無条件のテレスコープ連結と $\Pi$ 平坦化**：拡張環境 $(\Gamma, \Phi)$ 上で整形式な式 $M = {}^\Psi \dots$ は最初から $\Phi$ の長さを織り込んだ index をもつため，先頭連結 $\Phi \odot M$ と正規化 $\Pi$ 構成子 $\mathrm{mk\_pi}(\Phi, \Psi, B)$ は，index 版においても番号付け替えを一切伴わない単なるリスト連接 $\Phi \cdot \Psi$ となり，始点整合条件すら不要な無条件の構文等号（$\equiv$）を満たす．
3. **閉項の構文的不変性と走査回避としての $\Box$**：自由変数をもたない閉項 $C$ は，どの深さに現れても同一の構文木を保つ（$C^{\uparrow n}_c \equiv C$）．内層ノード $\mathsf{unbox}^\Phi(C)$ は座標変換ではなく「閉項の木走査 $O(\mathrm{size}(C))$ を $O(1)$ で打ち切る静的保証」として機能し，開いた引数への展開すらシフト不要の $O(1)$ アンラップ $C @ P$ となる．
4. **始対象 $0$ の出現によるモード理論の対称性の破れ（$\mathcal{M}_{\mathbb{D}} \to \mathcal{M}_{\mathbb{N}}$）**：座標空間が両側無限の $\mathbb{Z}$-torsor $\mathbb{D}$ から，**空文脈 $0 \in \mathbb{N}$ を始対象（最小元）にもつ半順序 $(\mathbb{N}, \le)$**（および順序保存単射圏 $\mathcal{W} = \Delta_{\mathrm{inj}}$）へと変化する．その結果：
   * 大域閉項抽出 $\mathsf{glob}$ は $i \to -\infty$ の極限ではなく **空文脈での評価 $\mathrm{ev}_0(A) = A(0)$** に簡約され，さらに Level 版では存在し得なかった第4の右随伴 $\mathsf{codisc}$（したがって凝集随伴4つ組とトップレベル様相 $\sharp$）が出現する．
   * Level 版で可逆な群 $\mathbb{Z}$ をなしていたシフト $\mathsf{sh}_k$ は非可逆化し，**先読みモナド $\mathsf{next}_k$ と切り捨て減算 freshness コモナド $\mathsf{fresh}_k$（$(\mathsf{fresh}_k A)(m) = A(m \stackrel{.}{-} k)$）からなる内部随伴対 $\mathsf{next}_k \dashv \mathsf{fresh}_k$** へと分裂する．

| 観点 | Level 版（$\mathbf{V}^\Pi + \mathcal{M}_{\mathbb{D}}$） | Index 版（$\mathbf{V}^\Pi_{\mathrm{idx}} + \mathcal{M}_{\mathbb{N}}$） |
| :--- | :--- | :--- |
| **構文ノードの形** | 始点付き：$i^\Phi x,\ i^\Phi(M\ P),\ i^\Phi \mathcal{U}_\ell,\ i^\Phi(\Pi^\Psi B)$ | 始点なし：${}^\Phi y,\ {}^\Phi(M\ P),\ {}^\Phi \mathcal{U}_\ell,\ {}^\Phi(\Pi^\Psi B)$ |
| **座標空間と基底圏** | 原点なし $\mathbb{Z}$-torsor $(\mathbb{D}, \le)$ | 始対象 $0$ つき半順序 $(\mathbb{N}, \le)$ ／ 弱化単射圏 $\mathcal{W} = \Delta_{\mathrm{inj}}$ |
| **不変に保たれる対象** | 外側の自由変数（束縛を潜っても番号不変） | 閉じた部分項（どの深さに置いても同一の構文木） |
| **シフトが発生する対象** | 深い位置へ弱化される式内部の**束縛変数**（$\ge x$） | 束縛の内側へ持ち込まれる式内の**自由変数**（$\ge c$） |
| **大域・局所の随伴列** | 3つ組：$\mathrm{colim}_{\mathbb{D}} \dashv \triangle \dashv \mathsf{glob}$（$\sharp$ は非存在） | **4つ組**：$\mathrm{colim}_{\mathbb{N}} \dashv \triangle \dashv \mathsf{glob}\,(\mathrm{ev}_0) \dashv \mathsf{codisc}$（$\Box$ と $\sharp$ が共存） |
| **スコープ移動モダリティ** | 可逆な平行移動群 $\mathsf{sh}_k$ ($k \in \mathbb{Z}$)：$\mathsf{next}_k^{-1} = \mathsf{fresh}_k$ | **非可逆な内部随伴 $\mathsf{next}_k \dashv \mathsf{fresh}_k$**（$m+k$ 対 $m \stackrel{.}{-} k$） |

## 2. スコープ空間 $\mathbb{N}$ と弱化単射圏 $\mathcal{W}$

### 2.1 自由変数枠 $\mathbb{N}$・切り捨て減算・基本弱化射

de Bruijn index において，文脈のサイズ（利用可能な自由変数の個数）は非負整数 $n \in \mathbb{N}$ で測られ，サイズ $n$ のスコープにおける自由変数の集合は有限順序集合 $[n] := \{0, 1, \dots, n - 1\}$（特に空スコープは $[0] = \emptyset$）で表される．ここで $0$ は最も内側（直近に導入された束縛変数），$n - 1$ は最も外側（根に最も近い変数）を指す．

$\mathbb{N}$ 上の基本演算として，通常の加算 $m + k$ に加え，**切り捨て減算（monus）** $m \stackrel{.}{-} k \in \mathbb{N}$ を以下で定める．

$$
m \stackrel{.}{-} k := \max(0,\ m - k) = \begin{cases} m - k & (m \ge k \text{ のとき}) \\ 0 & (m < k \text{ のとき}) \end{cases}
$$

任意の $m, j, k \in \mathbb{N}$ に対して結合対応則 $(m \stackrel{.}{-} j) \stackrel{.}{-} k = m \stackrel{.}{-} (j + k)$，右逆元則 $(m + k) \stackrel{.}{-} k = m$，および不等式 $m \le (m \stackrel{.}{-} k) + k = \max(k, m)$ が成り立つ（すなわち一変数関数 $(-) + k \dashv (-) \stackrel{.}{-} k$ 自身が半順序 $(\mathbb{N}, \le)$ 上のガロア接続をなす）．

スコープ間の遷移を表す圏には，粒度の異なる以下の2段階がある．

1. **一般弱化単射圏 $\mathcal{W} = \Delta_{\mathrm{inj}}$（増強単体圏の単射部分圏）**：
   対象を $n \in \mathbb{N}$（集合 $[n]$），射 $\sigma : [n] \to [m]$ を狭義単調増加写像（順序保存単射：$0 \le \sigma(0) < \dots < \sigma(n-1) < m$）とする圏である．特に $[0] = \emptyset$ は $\mathcal{W}$ の**始対象**である．任意の閾値 $0 \le c \le n$ と挿入幅 $k \in \mathbb{N}$ に対し，位置 $c$ に $k$ 個の新規変数枠を挿入する**基本弱化射** $\mathrm{wk}_{c, k} : [n] \to [n + k]$ が
   $$\mathrm{wk}_{c, k}(y) := \begin{cases} y & (0 \le y < c) \\ y + k & (c \le y < n) \end{cases}$$
   で定まり，束縛を1段潜る関手 $S_1 : \mathcal{W} \to \mathcal{W}$（$S_1(n) = n + 1$，$S_1(\sigma)(0) = 0$，$S_1(\sigma)(y + 1) = \sigma(y) + 1$）に対して $S_1(\mathrm{wk}_{c, k}) = \mathrm{wk}_{c + 1, k}$ を満たす．
2. **先頭弱化半順序圏 $(\mathbb{N}, \le)$**：
   外側環境を固定したまま先頭（位置 $c = 0$）に束縛変数を順次積んでいく先頭弱化射 $\mathrm{wk}_{0, m - n} : [n] \to [m]$（$y \mapsto y + (m - n)$，$n \le m$）のみからなる $\mathcal{W}$ の広い部分圏である．$\mathrm{wk}_{0, k} \circ \mathrm{wk}_{0, j} = \mathrm{wk}_{0, j + k}$ より，これは通常の半順序集合 $(\mathbb{N}, \le)$ と圏同型になり，**始対象 $0$ をもち，かつ有向（filtered：任意の $n_1, n_2$ に上界 $\max(n_1, n_2)$ が存在）**である．

### 2.2 非 fibrant スコープ添字としての役割

Level 版の $\mathbb{D}$ と同様，スコープサイズ $n \in \mathbb{N}$（環境長 $|\Gamma|$）は判断の外側を統制するメタレベルのパラメータであり，fibrant 宇宙 $\mathcal{U}_\ell$ の内部から「現在の文脈長 $n$」を参照して分岐する演算は存在しない．さらに index 版では構文ノード自体が始点ラベルを持たないため，閉項のシフト同変性は変換群の作用ではなく**構文上の恒等性（文字通りの同一木）**へと強化される．

## 3. 統合構文空間 $\Lambda^\Pi_{\mathrm{idx}}$ と基本代数演算

### 3.1 補助構文空間 $\Lambda^\Pi_{\mathrm{idx}}$

項・型・高階型族を単一の構文空間 $\Lambda^\Pi_{\mathrm{idx}}$ に統合し，始点ラベルを持たない以下の4規則のみで帰納的に定義する．ここで $\Phi, \Psi \in (\Lambda^\Pi_{\mathrm{idx}})^*$ は式の有限列（空列を $()$，先頭追加を $A\Phi$，連接を $\Phi \cdot \Psi$，長さを $|\Phi| \in \mathbb{N}$）である．

$$
\frac{\Phi : (\Lambda^\Pi_{\mathrm{idx}})^* \quad y : \mathbb{N}}{{}^\Phi y : \Lambda^\Pi_{\mathrm{idx}}} \text{ var} \qquad
\frac{\Phi : (\Lambda^\Pi_{\mathrm{idx}})^* \quad M : \Lambda^\Pi_{\mathrm{idx}} \quad P : \Lambda^\Pi_{\mathrm{idx}}}{{}^\Phi(M\ P) : \Lambda^\Pi_{\mathrm{idx}}} \text{ app}
$$

$$
\frac{\Phi : (\Lambda^\Pi_{\mathrm{idx}})^* \quad \ell : \mathbb{N}}{{}^\Phi \mathcal{U}_\ell : \Lambda^\Pi_{\mathrm{idx}}} \text{ sort} \qquad
\frac{\Phi : (\Lambda^\Pi_{\mathrm{idx}})^* \quad \Psi : (\Lambda^\Pi_{\mathrm{idx}})^* \quad B : \Lambda^\Pi_{\mathrm{idx}}}{{}^\Phi(\Pi^\Psi B) : \Lambda^\Pi_{\mathrm{idx}}} \text{ pi}
$$

すべての式 $M : \Lambda^\Pi_{\mathrm{idx}}$ に対し，先頭の束縛テレスコープを $\overline{M} := \Phi$，その長さを $|M| := |\Phi| \in \mathbb{N}$ と定める．

1. 先頭テレスコープ $\Phi = (A_0, A_1, \dots, A_{m-1})$ は $m$ 個の連続する $\lambda$ 抽象を表す．ここで $A_k$ は先行する $k$ 個の束縛変数の下で記述され，$A_{k-1}$ が index $0$，$A_0$ が index $k - 1$ として参照される．本体（`var` の $y$，`app` の $M, P$，`pi` の $\Psi$）は $\Phi$ の $m$ 個すべての束縛を潜ったスコープにある．
2. $|M| = 0$（$\Phi = ()$）のとき，${}^{()} \mathcal{U}_\ell$ は第 $\ell$ 宇宙型，${}^{()}(\Pi^\Psi B)$ はドメイン列 $\Psi$ と（さらに $|\Psi|$ 個の束縛を潜った）コドメイン $B$ からなる依存積型を表す．
3. $|M| > 0$（$\Phi \neq ()$）のとき，${}^\Phi \mathcal{U}_\ell$ や ${}^\Phi(\Pi^\Psi B)$ は高階型族を表す．たとえば $\mathrm{Endo} = \lambda(A : \mathcal{U}_0).(A \to A)$ は，どの深さにおいても単一の `pi` ノード ${}^{({}^{()} \mathcal{U}_0)}\big(\Pi^{({}^{()} 0)} ({}^{()} 1)\big)$ として一意に表現される（ドメイン内では $A$ が直近束縛 $0$ であり，コドメイン内では引数 $x : A$ が $0$，$A$ が $1$ となる）．

### 3.2 連結演算 $\odot$ と正規化 $\Pi$ 作用

テレスコープ $\Phi \in (\Lambda^\Pi_{\mathrm{idx}})^*$ と式 $M : \Lambda^\Pi_{\mathrm{idx}}$ に対し，**連結演算** $\Phi \odot M : \Lambda^\Pi_{\mathrm{idx}}$ を以下で定義する．

$$
\begin{align*}
\Phi \odot ({}^\Psi y) &:= {}^{\Phi \cdot \Psi} y &
\Phi \odot ({}^\Psi(N\ P)) &:= {}^{\Phi \cdot \Psi}(N\ P) \\
\Phi \odot ({}^\Psi \mathcal{U}_\ell) &:= {}^{\Phi \cdot \Psi} \mathcal{U}_\ell &
\Phi \odot ({}^\Psi(\Pi^\Xi B)) &:= {}^{\Phi \cdot \Psi}(\Pi^\Xi B)
\end{align*}
$$

同様に，空ドメイン $\Psi = ()$ の消去と入れ子の純粋 $\Pi$ 型の平坦化を行う**正規化 $\Pi$ 構成子** $\mathrm{mk\_pi}(\Phi, \Psi, B)$ および**テレスコープの左 $\Pi$ 作用** $\Pi^\Psi B$ を以下で定義する．

$$
\mathrm{mk\_pi}(\Phi, \Psi, B) := \begin{cases}
\Phi \odot B & (\Psi = () \text{ のとき}) \\
{}^\Phi(\Pi^{\Psi \cdot \Xi} C) & (\Psi \neq () \text{ かつ } B = {}^{()}(\Pi^\Xi C) \text{ のとき}) \\
{}^\Phi(\Pi^\Psi B) & (\text{それ以外のとき})
\end{cases}
$$

$$
\Pi^\Psi B := \mathrm{mk\_pi}((), \Psi, B)
$$

始点ラベルが存在しないため，$() \odot M \equiv M$ および $(\Phi_1 \cdot \Phi_2) \odot M \equiv \Phi_1 \odot (\Phi_2 \odot M)$ が無条件に成立し，さらに**いかなる付帯条件もなしに**任意の $\Phi_1, \Phi_2, \Psi_1, \Psi_2, B$ に対して以下の2つのモノイド作用則が構文等号（$\equiv$）として厳密に成り立つ．

$$
\Phi_1 \odot \mathrm{mk\_pi}(\Phi_2, \Psi, B) \equiv \mathrm{mk\_pi}(\Phi_1 \cdot \Phi_2, \Psi, B), \qquad
\Pi^{\Psi_1 \cdot \Psi_2} B \equiv \Pi^{\Psi_1}\big(\Pi^{\Psi_2} B\big)
$$

### 3.3 閾値付き引き上げ（依存弱化）$M^{\uparrow n}_c$

基本弱化射 $\mathrm{wk}_{c, n}$（2.1 節）に対応し，閾値（cutoff）$c \in \mathbb{N}$ 以上の自由変数を $+n$（$n \in \mathbb{N}$）シフトし，$c$ 未満の内部束縛変数を固定する**引き上げ（依存弱化）演算** $M^{\uparrow n}_c$ を定義する．テレスコープを1要素進むごとに局所束縛が1つ増えるため，閾値 $c$ を $+1$ ずつ増やして適用する．

$$
()^{\uparrow n}_c := (), \qquad (A\Theta')^{\uparrow n}_c := (A^{\uparrow n}_c)\,(\Theta'^{\uparrow n}_{c + 1})
$$

$\Theta' := \Theta^{\uparrow n}_c$ とおくと，各ノードに対する $M^{\uparrow n}_c$ は以下で定まる（`pi` のコドメイン $B$ は $\Theta$ と $\Psi$ の双方を潜るため，閾値が $c + |\Theta| + |\Psi|$ となる点に注意）．

$$
({}^\Theta y)^{\uparrow n}_c := \begin{cases}
{}^{\Theta'} y & (y < c + |\Theta| \text{ のとき}) \\
{}^{\Theta'} (y + n) & (c + |\Theta| \le y \text{ のとき})
\end{cases}
$$

$$
\begin{align*}
({}^\Theta(P\ Q))^{\uparrow n}_c &:= {}^{\Theta'}\big(P^{\uparrow n}_{c + |\Theta|}\ Q^{\uparrow n}_{c + |\Theta|}\big) \\
({}^\Theta \mathcal{U}_\ell)^{\uparrow n}_c &:= {}^{\Theta'} \mathcal{U}_\ell \\
({}^\Theta(\Pi^\Psi B))^{\uparrow n}_c &:= {}^{\Theta'}\big(\Pi^{\Psi^{\uparrow n}_{c + |\Theta|}}\ B^{\uparrow n}_{c + |\Theta| + |\Psi|}\big)
\end{align*}
$$

この定義は以下の基本代数則を満たす．
* **閉項の不変性**：自由変数を持たない閉式 $C$（任意の `var` 部分式が外側の束縛数未満の index のみを参照する式）および任意の $n, c \in \mathbb{N}$ に対し，$C^{\uparrow n}_c \equiv C$ が構文等号として成り立つ．
* **弱化の合成則**：$c_1 \le c_2 \le c_1 + m$ のとき，$(E^{\uparrow m}_{c_1})^{\uparrow n}_{c_2} \equiv E^{\uparrow (m + n)}_{c_1}$ が成り立つ．また $\mathrm{mk\_pi}$ 正規形に対して $(\Pi^\Psi B)^{\uparrow n}_c \equiv \Pi^{\Psi^{\uparrow n}_c}(B^{\uparrow n}_{c + |\Psi|})$ が成り立つ．

### 3.4 依存代入 $\mathrm{sub}$ と二項関数適用演算 $@$

外側環境 $\Delta$ で整形式な式 $P$ を，$k$ 個（$k \in \mathbb{N}$）の内側束縛を隔てた対象変数（index $k$）へ代入して変数枠を1つ詰める**依存代入関数** $\mathrm{sub}(P, k, Q)$ を定義する．テレスコープに対する補助代入 $\mathrm{sub\_tele}(P, k, \Phi)$ は要素を1つ進むごとに $k$ を $+1$ ずつ増やす．

$$
\mathrm{sub\_tele}(P, k, ()) := (), \qquad
\mathrm{sub\_tele}(P, k, A\Phi') := \mathrm{sub}(P, k, A)\,\mathrm{sub\_tele}(P, k + 1, \Phi')
$$

$\Theta' := \mathrm{sub\_tele}(P, k, \Theta)$ とおくと，本体位置では対象変数の index が $k + |\Theta|$ に移動していることから，$\mathrm{sub}(P, k, Q)$ は次の4式で与えられる．

$$
\mathrm{sub}(P, k, {}^\Theta y) := \begin{cases}
{}^{\Theta'} y & (y < k + |\Theta| \text{ のとき}) \\
\Theta' \odot P^{\uparrow (k + |\Theta|)}_0 & (y = k + |\Theta| \text{ のとき}) \\
{}^{\Theta'} (y - 1) & (y > k + |\Theta| \text{ のとき})
\end{cases}
$$

$$
\begin{align*}
\mathrm{sub}(P, k, {}^\Theta(M\ N)) &:= {}^{\Theta'}\big(\mathrm{sub}(P, k + |\Theta|, M)\ \mathrm{sub}(P, k + |\Theta|, N)\big) \\
\mathrm{sub}(P, k, {}^\Theta \mathcal{U}_\ell) &:= {}^{\Theta'} \mathcal{U}_\ell \\
\mathrm{sub}(P, k, {}^\Theta(\Pi^\Psi B)) &:= \mathrm{mk\_pi}\big(\Theta',\ \mathrm{sub\_tele}(P, k + |\Theta|, \Psi),\ \mathrm{sub}(P, k + |\Theta| + |\Psi|, B)\big)
\end{align*}
$$

最後に，$|M| > 0$（$\overline{M} = A\Psi$）を満たす任意の式 $M$ と引数 $P$ に対する**関数適用演算** $M @ P$ を一様に定義する．

$$
\begin{align*}
({}^{A\Psi} y) @ P &:= \mathrm{sub}(P, 0, {}^\Psi y) &
({}^{A\Psi}(N\ Q)) @ P &:= \mathrm{sub}(P, 0, {}^\Psi(N\ Q)) \\
({}^{A\Psi} \mathcal{U}_\ell) @ P &:= \mathrm{sub}(P, 0, {}^\Psi \mathcal{U}_\ell) &
({}^{A\Psi}(\Pi^\Xi B)) @ P &:= \mathrm{sub}(P, 0, {}^\Psi(\Pi^\Xi B))
\end{align*}
$$

任意の $\mathrm{mk\_pi}$ 正規式 $E$，任意の式 $P$，および任意の $k \in \mathbb{N}$ に対し，以下の2つの基本恒等式（弱化消去則と $(\eta)$ 復元則）が構文等号として厳密に成り立つ．

$$
\mathrm{sub}\big(P,\; k,\; E^{\uparrow 1}_k\big) \equiv E, \qquad
\mathrm{sub}\big({}^{()} 0,\; k,\; E^{\uparrow 1}_{k + 1}\big) \equiv E
$$

## 4. 依存型体系 $\mathbf{V}^\Pi_{\mathrm{idx}}$ の型規則・計算規則とメタ性質

### 4.1 型列環境 $\mathbf{Ctx}_n$ と引き上げ参照

長さ $n \in \mathbb{N}$ の型環境 $\Gamma \in \mathbf{Ctx}_n$（$|\Gamma| = n$）は，外側から内側へ順次積まれた型の列として帰納的に定義される．

* **空環境と拡張**：空環境を $\cdot \in \mathbf{Ctx}_0$，1変数拡張を $(\Gamma, A) \in \mathbf{Ctx}_{n+1}$ と書く．テレスコープ $\Phi$ による区間拡張は $(\Gamma, ()) := \Gamma$，$(\Gamma, A\Phi') := ((\Gamma, A), \Phi') \in \mathbf{Ctx}_{n + |\Phi|}$ で定まる．
* **末尾切り落とし $\Gamma|_{\mathrm{drop}\ k} \in \mathbf{Ctx}_{n \stackrel{.}{-} k}$**：直近に導入された $\min(n, k)$ 個の束縛変数を環境末尾から除去する操作を，$\Gamma|_{\mathrm{drop}\ 0} := \Gamma$，$\cdot|_{\mathrm{drop}\ (k+1)} := \cdot$，$(\Gamma', A)|_{\mathrm{drop}\ (k+1)} := \Gamma'|_{\mathrm{drop}\ k}$ で定める．特に $(\Gamma, \Phi)|_{\mathrm{drop}\ |\Phi|} = \Gamma$ であり，$k \ge |\Gamma|$ のとき $\Gamma|_{\mathrm{drop}\ k} = \cdot$（空環境）となる．
* **型参照 $\mathrm{lookup\_at}(\Gamma, y)$**：$0 \le y < |\Gamma|$ に対し，導入時点のスコープから現在のスコープ末尾まで $y + 1$ 段だけ先頭引き上げした型を返す．
  $$\mathrm{lookup\_at}\big((\Gamma', A),\ 0\big) := A^{\uparrow 1}_0, \qquad \mathrm{lookup\_at}\big((\Gamma', A),\ y + 1\big) := \big(\mathrm{lookup\_at}(\Gamma',\ y)\big)^{\uparrow 1}_0$$

### 4.2 $\mathbf{V}^\Pi_{\mathrm{idx}}$ の相互帰納的推論規則

$\mathbf{V}^\Pi_{\mathrm{idx}}$ は始点添字を一切要しない以下の6種類の判断の相互帰納法として定義される（可述的な宇宙階層 $\mathcal{U}_0 : \mathcal{U}_1 : \dots$ を示す．$\mathcal{U}_0$ を非可述ソートとする変種 $\mathbf{V}^{\mathrm{CC}}_{\mathrm{idx}}$ では，`pi` および `pi-cong` の宇宙レベルを $\ell_B = 0$ のとき $0$，それ以外のとき $\max(\ell_\Psi, \ell_B)$ に置き換える）．

1. 環境の整形式性：$\vdash \Gamma \text{ ctx}$
2. 環境の定義的等式：$\vdash \Gamma = \Gamma' \text{ ctx}$
3. テレスコープの整形式性：$\Gamma \vdash \Phi \text{ tele} : \ell$
4. 項・型の型付け判断：$\Gamma \vdash M : T$
5. 項・型の定義的等式判断：$\Gamma \vdash M = N : T$
6. テレスコープの定義的等式：$\Gamma \vdash \Phi = \Phi' \text{ tele} : \ell$

**環境形成規則およびテレスコープ形成規則**

$$
\frac{}{\vdash \cdot \text{ ctx}} \text{ c-emp} \qquad
\frac{\vdash \Gamma \text{ ctx} \quad \Gamma \vdash A : {}^{()} \mathcal{U}_\ell}{\vdash (\Gamma, A) \text{ ctx}} \text{ c-ext}
$$

$$
\frac{\vdash \Gamma \text{ ctx}}{\Gamma \vdash () \text{ tele} : 0} \text{ t-nil} \qquad
\frac{\Gamma \vdash A : {}^{()} \mathcal{U}_{\ell_1} \quad \Gamma, A \vdash \Phi' \text{ tele} : \ell_2}{\Gamma \vdash A\Phi' \text{ tele} : \max(\ell_1, \ell_2)} \text{ t-cons}
$$

`c-ext` の反復により，$\Gamma \vdash \Phi \text{ tele} : \ell$ ならば自動的に $\vdash \Gamma \text{ ctx}$ および $\vdash (\Gamma, \Phi) \text{ ctx}$ が成り立つ．環境等式 $\vdash \Gamma = \Gamma' \text{ ctx}$ は同じ長さの環境間の成分ごとの型等式と同値関係として定義される．

**型付け規則**

$$
\frac{\Gamma \vdash \Phi \text{ tele} : \ell \quad \mathrm{lookup\_at}((\Gamma, \Phi),\ y) = T}{\Gamma \vdash {}^\Phi y : \Pi^\Phi T} \text{ var}
$$

$$
\frac{\Gamma \vdash \Phi \text{ tele} : \ell \quad \Gamma, \Phi \vdash M : \Pi^{(A)} B \quad \Gamma, \Phi \vdash P : A}{\Gamma \vdash {}^\Phi(M\ P) : \Pi^\Phi\big(\mathrm{sub}(P,\ 0,\ B)\big)} \text{ app}
$$

$$
\frac{\Gamma \vdash \Phi \text{ tele} : \ell_\Phi}{\Gamma \vdash {}^\Phi \mathcal{U}_\ell : \Pi^\Phi\big({}^{()} \mathcal{U}_{\ell + 1}\big)} \text{ sort}
$$

$$
\frac{\Psi \neq () \quad \Gamma \vdash \Phi \text{ tele} : \ell_\Phi \quad \Gamma, \Phi \vdash \Psi \text{ tele} : \ell_\Psi \quad \Gamma, \Phi, \Psi \vdash B : {}^{()} \mathcal{U}_{\ell_B}}{\Gamma \vdash \mathrm{mk\_pi}(\Phi, \Psi, B) : \Pi^\Phi\big({}^{()} \mathcal{U}_{\max(\ell_\Psi, \ell_B)}\big)} \text{ pi}
$$

$$
\frac{\Gamma \vdash M : A \quad \Gamma \vdash A = B : {}^{()} \mathcal{U}_\ell}{\Gamma \vdash M : B} \text{ conv} \qquad
\frac{\Gamma \vdash M : T \quad \vdash \Gamma = \Gamma' \text{ ctx}}{\Gamma' \vdash M : T} \text{ ctx-conv}
$$

**等式計算規則（$(\alpha)$ および独立の $(\xi)$ は不要）**

同値律（反射・対称・推移），型変換律，環境変換律，テレスコープと各ノードの合同規則（`pi` については平坦化正規形を保つ下記の `pi-cong`）に加え，計算の中核は単一の $(\beta)$ 規則のみで与えられる．

$$
\frac{\Psi \neq () \quad \Gamma \vdash \Phi = \Phi' \text{ tele} : \ell_\Phi \quad \Gamma, \Phi \vdash \Psi = \Psi' \text{ tele} : \ell_\Psi \quad \Gamma, \Phi, \Psi \vdash B = B' : {}^{()} \mathcal{U}_{\ell_B}}{\Gamma \vdash \mathrm{mk\_pi}(\Phi, \Psi, B) = \mathrm{mk\_pi}(\Phi', \Psi', B') : \Pi^\Phi\big({}^{()} \mathcal{U}_{\max(\ell_\Psi, \ell_B)}\big)} \text{ pi-cong}
$$

$$
\frac{\Gamma \vdash \Phi \text{ tele} : \ell \quad \Gamma, \Phi \vdash M : \Pi^{(A)} B \quad \Gamma, \Phi \vdash P : A \quad |M| > 0}{\Gamma \vdash {}^\Phi(M\ P) = \Phi \odot (M @ P) : \Pi^\Phi\big(\mathrm{sub}(P,\ 0,\ B)\big)} \ (\beta)
$$

### 4.3 基本メタ定理と具体例

1. **型整形式性（Type Validity）**：$\Gamma \vdash M : T$ ならば $\vdash \Gamma \text{ ctx}$ であり，ある $\ell \in \mathbb{N}$ が存在して $\Gamma \vdash T : {}^{()} \mathcal{U}_\ell$ が成り立つ．また任意の閉項 $\cdot \vdash C : T_0$ において $C$ と $T_0$ は自由変数を持たず，任意の $n, c \in \mathbb{N}$ に対し $C^{\uparrow n}_c \equiv C$ かつ $T_0^{\uparrow n}_c \equiv T_0$ を満たす．
2. **依存弱化定理**：$|\Xi| = n$，$\Delta \vdash \Xi \text{ tele} : \ell$，かつ $|\Upsilon| = c$ とする．$(\Delta, \Upsilon) \vdash P : T$ ならば，$(\Delta, \Xi, \Upsilon^{\uparrow n}_0) \vdash P^{\uparrow n}_c : T^{\uparrow n}_c$ が成り立つ（ここで $\Upsilon^{\uparrow n}_0$ は 3.3 節の定義により $\Upsilon$ の第 $r$ 要素を閾値 $r$ で $+n$ 引き上げる）．特に閉項 $\cdot \vdash C : T_0$ は任意の整形式環境 $\vdash \Gamma \text{ ctx}$ の下でそのまま $\Gamma \vdash C : T_0$ と型付けされる．
3. **依存代入定理と型保存**：$\Delta \vdash P : A$ かつ $(\Delta, A, \Xi) \vdash Q : T$（$|\Xi| = k$）ならば，$(\Delta, \mathrm{sub\_tele}(P, 0, \Xi)) \vdash \mathrm{sub}(P, k, Q) : \mathrm{sub}(P, k, T)$ が成り立つ．特に $|M| > 0$ のとき（$\Pi$ 型の単射性のもとで），$\Delta \vdash M : \Pi^{(A)} B$ かつ $\Delta \vdash P : A$ ならば $\Delta \vdash M @ P : \mathrm{sub}(P, 0, B)$ となる．

**計算例（多相恒等関数と高階型族）**：
* 多相恒等関数 $I_{\mathrm{poly}} := {}^{({}^{()} \mathcal{U}_0,\ {}^{()} 0)} 0$ は，空環境を含む任意の整形式環境下で同一の型 ${}^{()}\big(\Pi^{({}^{()} \mathcal{U}_0,\ {}^{()} 0)} ({}^{()} 1)\big)$ をもつ．環境 $\Gamma = ({}^{()} \mathcal{U}_0)$ 上の自由型変数 $T := {}^{()} 0$ に適用すると，$I_{\mathrm{poly}} @ T \equiv {}^{(T)} 0$（単相恒等関数）を返す．
* 高階型族 $\mathrm{Endo} := {}^{({}^{()} \mathcal{U}_0)}\big(\Pi^{({}^{()} 0)} ({}^{()} 1)\big)$ を $T = {}^{()} 0$ に適用すると，コドメイン側で $T^{\uparrow 1}_0 = {}^{()} 1$ が自動計算され $\mathrm{Endo} @ T \equiv {}^{()}(\Pi^{({}^{()} 0)} ({}^{()} 1))$（すなわち $T \to T$）となる．さらに $\mathrm{Endo} @ (\mathrm{Endo} @ T)$ は $\mathrm{mk\_pi}$ の平坦化により ${}^{()}\big(\Pi^{({}^{()}(\Pi^{({}^{()} 0)} ({}^{()} 1)),\ {}^{()} 1)} ({}^{()} 2)\big)$（すなわち $(T \to T) \to T \to T$：第2引数とコドメインで環境中の $T$ がそれぞれ index $1, 2$ へ正確にシフトされた正規形）へと直接簡約される．

## 5. Index スコープのモード理論 $\mathcal{M}_{\mathbb{N}}$ と Multimodal 拡張

### 5.1 厳密2-圏 $\mathcal{M}_{\mathbb{N}}$ の定義

先頭弱化半順序 $(\mathbb{N}, \le)$ 上の共変前層トポス $\mathbf{Set}^{(\mathbb{N}, \le)}$（スコープサイズ $n \le m$ に沿って先頭引き上げ $(\_)^{\uparrow (m-n)}_0$ で遷移する型の空間）と集合圏 $\mathbf{Set}$ の間の構造から，index 版のモード理論 $\mathcal{M}_{\mathbb{N}}$ が定まる（1-射の向きは意味論的な右随伴関手＝様相型構成子の向きに合わせる）．

**0-射（Modes）**
* **$\mathbf{g}$（大域モード）**：自由変数を持たない閉対象・純粋データのモード（意味論：$\mathbf{Set}$）．
* **$\mathbf{i}$（index スコープモード）**：自由変数枠の個数 $n \in \mathbb{N}$ に添字づけられた $\mathbf{V}^\Pi_{\mathrm{idx}}$ のモード（意味論：$\mathbf{Set}^{(\mathbb{N}, \le)}$）．

**2系統の随伴列と 1-射（Modalities）**

1. **凝集随伴4つ組（Cohesive Adjoint Quadruple）**：
   $(\mathbb{N}, \le)$ は**有向（filtered）**であると同時に**始対象（最小元）$0 \in \mathbb{N}$** をもつ．このため，極限関手 $\lim_{\mathbb{N}}$ は始対象 $0$ での評価関手 $\mathrm{ev}_0(A) = A(0)$ と自然同型になり，すべての極限だけでなくすべての余極限も保存して第4の右随伴 $\nabla$（余離散埋め込み）を獲得する：
   $$\mathrm{colim}_{\mathbb{N}} \;\dashv\; \Delta \,(\triangle) \;\dashv\; \mathrm{ev}_0 \,(\mathsf{glob}) \;\dashv\; \nabla \,(\mathsf{codisc})$$
   ここで $\mathrm{colim}_{\mathbb{N}}$（有向余極限）・$\Delta$・$\mathrm{ev}_0$ はいずれも**左完全（lex：終対象と引き戻しを含む全有限極限を厳密に保存）**であるため，空文脈上のロックが自明化（$\cdot.\{\mu\} \cong \cdot$）する幾何学的モダリティ（lex DRA）となる（Level 版の $(\mathbb{D}, \le)$ では最小元が存在せず $\lim_{\mathbb{D}} y(i) = \emptyset$ となるため，第4の右随伴 $\nabla$ は存在しなかった）．
2. **スコープ移動の非対称随伴3つ組（$k \in \mathbb{N}$）**：
   スコープを $+k$ 進める関手 $S_k(n) = n + k$ の前合成 $(S_k)^*$ と左右の Kan 拡張から，随伴列
   $$(S_k)_! \;\dashv\; (S_k)^* \,(\mathsf{next}_k) \;\dashv\; (S_k)_* \,(\mathsf{fresh}_k)$$
   が得られる．
   * 左 Kan 拡張 $(S_k)_!$ は，$m < k$ のとき添字圏 $\{n \in \mathbb{N} \mid n + k \le m\}$ が空となるため $\emptyset$，$m \ge k$ のとき終対象 $n = m - k$ での値 $\Gamma(m - k)$ となる．引き戻しは保存するが，$k > 0$ では $((S_k)_! 1)(0) = \emptyset \neq 1(0)$ となり**終対象を保存しない**（$\cdot.\{\mathsf{next}_k\} \not\cong \cdot$）．したがって $\mathsf{next}_k$ は空文脈ロックが消去できないガード付き先読みモダリティ（「少なくとも深さ $k$ 以上のスコープでのみ有効」な文脈 $y(k)$ を要求する様相）となる．
   * 右 Kan 拡張 $(S_k)_*$ は，添字圏 $\{n \in \mathbb{N} \mid m \le n + k\}$ が常に最小元 $n = m \stackrel{.}{-} k$ をもつため **$((S_k)_* A)(m) \cong A(m \stackrel{.}{-} k)$** と閉じた式で求まる．その左随伴 $(S_k)^* = \mathsf{next}_k$ は全極限を厳密に保存するため，**$\mathsf{fresh}_k$ は左完全ロックをもつ lex DRA モダリティ**となる．

| モダリティ $\mu$ | モード間の型 | 意味論（右随伴関手） | 左随伴（文脈ロック $-\,.\,\{\mu\}$） | 左完全ロック (lex) | 型理論的な意味 |
| :--- | :--- | :--- | :--- | :---: | :--- |
| $\triangle$ | $\mathbf{g} \to \mathbf{i}$ | $(\Delta S)(n) = S$ | $\mathrm{colim}_{n \in \mathbb{N}} \Gamma(n)$ | ○ | 自由変数を含まない純粋データの定数埋め込み |
| $\mathsf{glob}$ | $\mathbf{i} \to \mathbf{g}$ | $\mathrm{ev}_0(A) = A(0)$ | $(\Delta \Gamma_0)(n) = \Gamma_0$ | ○ | 空文脈 $n = 0$ での評価による完全閉項の抽出 |
| $\mathsf{codisc}$ | $\mathbf{g} \to \mathbf{i}$ | $n=0$ で $S$，$n>0$ で $1$ | $\mathrm{ev}_0(\Gamma) = \Gamma(0)$ | ○ | トップレベル $n=0$ でのみ情報を保持する余離散埋め込み |
| $\Box := \triangle \circ \mathsf{glob}$ | $\mathbf{i} \to \mathbf{i}$ | $(\Box A)(n) = A(0)$ | $\Delta(\mathrm{colim}_{\mathbb{N}} \Gamma)$ | ○ | 全深さで同一構文木を共有し走査を省く閉項コモナド（$\flat$） |
| $\sharp := \mathsf{codisc} \circ \mathsf{glob}$ | $\mathbf{i} \to \mathbf{i}$ | $n=0$ で $A(0)$，$n>0$ で $1$ | $(\Box \Gamma)(n) = \Gamma(0)$ | ○ | 束縛内部（$n>0$）で単元型 $1$ に潰れるトップレベル専用モナド |
| $\mathsf{next}_k$ ($k \in \mathbb{N}$) | $\mathbf{i} \to \mathbf{i}$ | $A(n + k)$ | $n < k$ で $\emptyset$，$n \ge k$ で $\Gamma(n - k)$ | $k=0$ のみ | $k$ 段深い将来スコープの先読みモナド（終対象非保存） |
| $\mathsf{fresh}_k$ ($k \in \mathbb{N}$) | $\mathbf{i} \to \mathbf{i}$ | $A(n \stackrel{.}{-} k)$ | $(\mathsf{next}_k \Gamma)(n) = \Gamma(n + k)$ | ○ | 直近 $k$ 個の束縛変数 $[0, k)$ への非依存性コモナド |

**1-射の合成則と 2-射（Natural Transformations）**

1. **モノイド則と内部随伴 $\mathsf{next}_k \dashv \mathsf{fresh}_k$**：
   $$\mathsf{next}_0 = \mathrm{id}_{\mathbf{i}}, \qquad \mathsf{next}_j \circ \mathsf{next}_k = \mathsf{next}_{j + k}, \qquad \mathsf{fresh}_0 \cong \mathrm{id}_{\mathbf{i}}, \qquad \mathsf{fresh}_j \circ \mathsf{fresh}_k \cong \mathsf{fresh}_{j + k}$$
   さらに $(m + k) \stackrel{.}{-} k = m$ および $m \le (m \stackrel{.}{-} k) + k = \max(k, m)$ より，$\mathcal{M}_{\mathbb{N}}$ の内部で **モダリティ間の随伴 $\mathsf{next}_k \dashv \mathsf{fresh}_k$** が成り立つ：
   $$\eta^{\mathrm{adj}}_k : \mathrm{id}_{\mathbf{i}} \Longrightarrow \mathsf{fresh}_k \circ \mathsf{next}_k \quad (\text{非可逆}), \qquad \varepsilon^{\mathrm{adj}}_k : \mathsf{next}_k \circ \mathsf{fresh}_k \xrightarrow{\;\sim\;} \mathrm{id}_{\mathbf{i}} \quad (\text{可逆})$$
2. **大域モダリティとの非対称な結合則**：
   $$\mathsf{glob} \circ \triangle = \mathrm{id}_{\mathbf{g}}, \qquad \mathsf{glob} \circ \mathsf{codisc} \cong \mathrm{id}_{\mathbf{g}}, \qquad \mathsf{next}_k \circ \triangle = \triangle, \qquad \mathsf{fresh}_k \circ \triangle \cong \triangle, \qquad \mathsf{glob} \circ \mathsf{fresh}_k \cong \mathsf{glob}$$
   これより $\mathsf{next}_k \circ \Box = \Box$ および $\mathsf{fresh}_k \circ \Box \cong \Box \cong \Box \circ \mathsf{fresh}_k$ が成り立つ．一方，$(\mathsf{glob} \circ \mathsf{next}_k)(A) = A(k)$ は開いたスコープ $k$ の値となるため Level 版と異なり $\mathsf{glob}$ と同型にはならず，一方向の埋め込み 2-射 $\mathrm{id}_{\mathsf{glob}} \star \eta_k : \mathsf{glob} \Longrightarrow \mathsf{glob} \circ \mathsf{next}_k$（および $\Box \Longrightarrow \Box \circ \mathsf{next}_k$）のみをもつ．
3. **段階的遮断フィルトレーションと凝集列**：
   任意の $j \ge k \in \mathbb{N}$ と $m \in \mathbb{N}$ に対し $0 \le m \stackrel{.}{-} j \le m \stackrel{.}{-} k \le m \le m + k \le m + j$ が成り立つことから，2-射の無限鎖
   $$\Box \;\Longrightarrow\; \cdots \;\Longrightarrow\; \mathsf{fresh}_2 \;\Longrightarrow\; \mathsf{fresh}_1 \;\Longrightarrow\; \mathrm{id}_{\mathbf{i}} \;\Longrightarrow\; \mathsf{next}_1 \;\Longrightarrow\; \mathsf{next}_2 \;\Longrightarrow\; \cdots$$
   と，凝集様相の標準列 $\Box \xrightarrow{\varepsilon_{\Box}} \mathrm{id}_{\mathbf{i}} \xrightarrow{\eta_{\sharp}} \sharp$（べき等 S4 コモナド $\Box$ とべき等モナド $\sharp$）が $\mathrm{id}_{\mathbf{i}}$ で交差する．特に未来への弱化単位 $\eta_k : \mathrm{id}_{\mathbf{i}} \Rightarrow \mathsf{next}_k$（成分 $A(m) \to A(m + k)$）と freshness 余単位 $\varepsilon_k : \mathsf{fresh}_k \Rightarrow \mathrm{id}_{\mathbf{i}}$（成分 $A(m \stackrel{.}{-} k) \to A(m)$）は，構文上いずれも先頭引き上げ $(\_)^{\uparrow r}_0$ として実現され，$\triangle S$ および $\Box A$ の上では恒等射に潰れる（$C^{\uparrow r}_0 \equiv C$）．

### 5.2 外層 MTT の様相規則と1階構文 $\mathbf{V}^\Pi_{\mathrm{idx}}$ への内在化

**外層 MTT の依存様相規則**

外層 MTT（論理文脈の変数 $x :^\mu A$ が index スコープ $n \in \mathbb{N}$ の外側に置かれる2層設定）では，任意の $\mu : p \to q,\ \nu : q \to r$ および 2-射 $\alpha : \mu \Rightarrow \mu'$（逆向きの文脈置換 $\mathsf{lock}_\alpha : \Gamma.\{\mu'\} \to \Gamma.\{\mu\}$ を誘導）に対し，以下の標準 MTT 規則が成り立つ．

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

前層トポス間の随伴として全 1-射は束縛変数名を用いない Fitch-style の射影除去（$\Gamma \vdash M : \langle \mu \mid A \rangle \implies \Gamma.\{\mu\} \vdash \mathsf{open}_\mu(M) : A$）も許容し，特に左完全ロックをもつ $\triangle, \mathsf{glob}, \mathsf{codisc}, \Box, \sharp, \mathsf{fresh}_k$ では空文脈上のロックが $\cdot.\{\mu\} \cong \cdot$ として消去できる（一方 $k > 0$ の $\mathsf{next}_k$ では $\cdot.\{\mathsf{next}_k\}$ が深さ $k$ 以上のガード条件として残る）．

**1階構文 $\mathbf{V}^\Pi_{\mathrm{idx}}$ への内在化**

すべての束縛が型列環境 $\Gamma \in \mathbf{Ctx}_n$ の末尾追加として直接 index を消費する内層1階構文 $\mathbf{V}^\Pi_{\mathrm{idx}}$ では，名前付き `let mod` を導入せず，4.1 節の環境操作と構文演算のみで以下のように内在化する．

* **$\mathsf{fresh}_k$ と切り捨て減算切り落とし**：長さ $n = |\Gamma|$ の環境における末尾切り落とし $\Gamma|_{\mathrm{drop}\ k} \in \mathbf{Ctx}_{n \stackrel{.}{-} k}$ に正確に対応する．$\Gamma|_{\mathrm{drop}\ k} \vdash N : A$ で導出された式は，余単位 $\varepsilon_k$ すなわち先頭引き上げ $N^{\uparrow (n - (n \stackrel{.}{-} k))}_0 : A^{\uparrow (n - (n \stackrel{.}{-} k))}_0$（$n \ge k$ のとき $N^{\uparrow k}_0 : A^{\uparrow k}_0$，$n < k$ のとき閉項性より $N : A$ そのまま）によって環境 $\Gamma$ へ埋め込まれる．
* **$\mathsf{glob}$ / $\Box$ と空環境閉項**：$\mathsf{glob}(A) = A(0)$ が文字通り空環境 $\cdot \in \mathbf{Ctx}_0$ での導出 $\cdot \vdash C : T_0$ と一致するため，Level 版のような基点 $d_0$ の選択や平行移動軌道の商を一切とることなく，閉項そのものを代表元として直接保持・配置できる（次節 5.3.3）．

### 5.3 各モダリティと $\Pi$・`app`・`@` の相互作用（$(\eta)$ 規則と $O(1)$ 走査回避）

1. **非依存関数型 $A \to B$ の様相分解とレトラクション**：
   環境 $\Gamma$ 上の型 $\Gamma \vdash A : {}^{()} \mathcal{U}_{\ell_1},\ \Gamma \vdash B : {}^{()} \mathcal{U}_{\ell_2}$ に対し，拡張環境 $(\Gamma, A)$ の切り落とし $(\Gamma, A)|_{\mathrm{drop}\ 1} = \Gamma$ 上で $B$ は整形式であるため，$\varepsilon_1$（先頭引き上げ $(\_)^{\uparrow 1}_0$）によって $(A \to B) := \Pi^{(A)}(B^{\uparrow 1}_0)$ と定義される．3.4 節の弱化消去則 $\mathrm{sub}(P, 0, B^{\uparrow 1}_0) \equiv B$ により，$M : A \to B$ を $P : A$ に適用した結果型は自動的に $B$ へ簡約される．
2. **依存 $\Pi$ 型に対する $(\eta)$ 規則の内在化（閾値 $1$ シフトとの整合）**：
   $\Gamma \vdash M_0 : \Pi^{(A)} B$ を拡張環境 $(\Gamma, A)$ へ $\varepsilon_1$ で1段引き上げると，3.3 節の規則により**ドメイン $A$ は閾値 $0$，コドメイン $B$ は自身の束縛変数を保護するため閾値 $1$ で引き上げられ**，$(\Gamma, A) \vdash M_0^{\uparrow 1}_0 : \Pi^{(A^{\uparrow 1}_0)}(B^{\uparrow 1}_1)$ となる（多引数平坦化された $\Pi$ 型でも $(\Pi^{(A)} B)^{\uparrow 1}_0 \equiv \Pi^{(A^{\uparrow 1}_0)}(B^{\uparrow 1}_1)$ が成立する）．これを直近の束縛変数 ${}^{()} 0 : A^{\uparrow 1}_0$ に適用すると，3.4 節の第2恒等式によりコドメイン型について
   $$\mathrm{sub}\big({}^{()} 0,\; 0,\; B^{\uparrow 1}_1\big) \equiv B$$
   が恒等的に成立する．したがって，自由変数非出現チェックを一切使わずに単一の `app` ノードで依存 $(\eta)$ 等式が型安全に定式化される：
   $$\frac{\Gamma \vdash M_0 : \Pi^{(A)} B}{\Gamma \vdash {}^{(A)}\big(M_0^{\uparrow 1}_0\ {}^{()} 0\big) = M_0 : \Pi^{(A)} B} \ (\eta)$$
   $|M_0| > 0$ のときは 3.4 節の第2恒等式と $(\beta)$・合同規則から自動的に導出され，$|M_0| = 0$ の中立項に対して固有の関数外延性を与える．
3. **$\Box$ による走査回避拡張 $\mathbf{V}^\Pi_{\mathrm{idx},\Box}$ と $\sharp$ の役割**：
   * 外層 MTT において $\Box$ は一方向の依存 K 射 $\langle \Box \mid \Pi(a : A). B(a) \rangle \to \Pi(x : \langle \Box \mid A \rangle).\ (\mathsf{let}_{\mathrm{id}}\ \mathsf{mod}_{\Box}(a) = x\ \mathsf{in}\ \langle \Box \mid B(a) \rangle)$ をもち（ドメインが $\triangle S$ のとき意味論で同型，構文では $\triangle$ の crisp 除去下で同型），一方 $\sharp$ は束縛内部（$n > 0$）で単元型 $1$ に潰れるため「トップレベル空文脈 $n = 0$ でのみ観測可能なモジュール境界仕様」を表現する．
   * 内層1階構文において，閉項 $C$ は元々 $C^{\uparrow n}_c \equiv C$ かつ $\mathrm{sub}(P, k, C) \equiv C$ を満たすが，素の構文木のままでは自由変数非出現を確認するため毎回 $O(\mathrm{size}(C))$ の木走査が発生する．そこで空環境で検証済みの閉項 $\cdot \vdash C : T_0$ を包む第5の `abs` なしノード $\mathsf{unbox}^\Phi(C)$（長さ $|\mathsf{unbox}^\Phi(C)| := |\Phi| + |C|$）を導入した拡張体系 $\mathbf{V}^\Pi_{\mathrm{idx},\Box}$ を考えると，連結・引き上げ・代入のすべてが $C$ の内部木を一切走査せず $O(1)$ で通過する：
     $$\Phi_1 \odot \mathsf{unbox}^{\Phi_2}(C) := \mathsf{unbox}^{\Phi_1 \cdot \Phi_2}(C), \qquad \big(\mathsf{unbox}^\Theta(C)\big)^{\uparrow n}_c := \mathsf{unbox}^{\Theta^{\uparrow n}_c}(C), \qquad \mathrm{sub}(P, k, \mathsf{unbox}^\Theta(C)) := \mathsf{unbox}^{\mathrm{sub\_tele}(P, k, \Theta)}(C)$$
     さらに $|\Phi| + |C| > 0$ のときの二項適用 $@$ では，**開いた一般項 $P$ へのオンデマンド展開すら座標シフト不要の $O(1)$ ポインタ参照 $C @ P$** となる：
     $$\begin{aligned}
     \mathsf{unbox}^{A\Psi}(C) @ P &:= \mathsf{unbox}^{\mathrm{sub\_tele}(P, 0, \Psi)}(C) \\
     \mathsf{unbox}^{()}(C) @ \mathsf{unbox}^{()}(P_0) &:= \mathsf{unbox}^{()}(C @ P_0) \qquad (|C| > 0) \\
     \mathsf{unbox}^{()}(C) @ P &:= C @ P \qquad (|C| > 0,\ P \text{ が上記以外の一般項})
     \end{aligned}$$
     また閉型 $T_0$ も弱化不変（$T_0^{\uparrow m}_0 \equiv T_0$）であるため，型付け規則と展開等式はシフトを一切含まない最小の形で与えられる：
     $$\frac{\cdot \vdash C : T_0 \quad \Gamma \vdash \Phi \text{ tele} : \ell}{\Gamma \vdash \mathsf{unbox}^\Phi(C) : \Pi^\Phi T_0} \text{ unbox} \qquad \frac{\cdot \vdash C : T_0 \quad \Gamma \vdash \Phi \text{ tele} : \ell}{\Gamma \vdash \mathsf{unbox}^\Phi(C) = \Phi \odot C : \Pi^\Phi T_0} \ (\text{unbox-}\varepsilon)$$
4. **一般弱化単射圏 $\mathcal{W} = \Delta_{\mathrm{inj}}$ への精緻化と内部 $\Pi$ 型の必然性**：
   基底圏を先頭弱化のみの $(\mathbb{N}, \le)$ から全挿入位置の単射を含む $\mathcal{W} = \Delta_{\mathrm{inj}}$（2.1 節）へ精緻化すると，始対象 $[0] = \emptyset$ の存在により $\Delta \dashv \mathrm{ev}_0 \dashv \nabla$（したがって $\mathsf{glob}, \mathsf{codisc}, \Box, \sharp$）はそのまま保存される．一方，$\mathcal{W}$ は有向圏ではないため（変数前層 $\mathrm{Var}(n) = [n]$ に対し $\mathrm{colim}_{\mathcal{W}} \mathrm{Var} = 1$ だが，順序保存単射が大小関係を保つため $\mathrm{colim}_{\mathcal{W}}(\mathrm{Var} \times \mathrm{Var}) = \{<, =, >\}$ の3点となり直積を保存しない），$\triangle$ の左随伴 $\mathrm{colim}_{\mathcal{W}}$ は左完全性（直積保存）を失う．また先頭1変数追加関手 $S_1([n]) = [n+1]$ に対し，$((S_1)_! 1)(m) \cong [m] = \mathrm{Var}(m)$ となって左随伴が終対象を保存せず，右 Kan 拡張も $((S_1)_* A)(2) \cong A(2) \times A(1)$（新変数を避ける成分と束縛する成分の直積）へと変化する．さらに一般項の代入（コントラクション）と先行変数の型 $A$ への依存を許す文脈圏 $\mathbf{Ctx}$ においては，束縛は各型 $A$ ごとの射影 $p_A : (\Gamma, A) \to \Gamma$ に沿った右随伴であるため，型に依らない単一のロックモダリティではなく fibrant 宇宙内部の依存積 $\Pi^{(A)} B$ として住む必然性がある．

## 6. Level 版 $\mathcal{M}_{\mathbb{D}}$・ParamDTT・処理系アーキテクチャとの総合比較

### 6.1 3つの様相体系の圏論的対照

| 特性 | Level 版 $\mathcal{M}_{\mathbb{D}}$（$\mathbf{Set}^{(\mathbb{D}, \le)}$） | Index 版 $\mathcal{M}_{\mathbb{N}}$（$\mathbf{Set}^{(\mathbb{N}, \le)}$） | ParamDTT（$\mathbf{Psh}(\mathbf{BPCube})$） |
| :--- | :--- | :--- | :--- |
| **統制する次元** | 束縛深さのアフィン座標 $i \in \mathbb{D}$ | 自由変数枠の個数 $n \in \mathbb{N}$ | 型・値間の関係（Bridge）と等号（Path） |
| **始対象・有向性** | 始対象なし・有向（filtered） | **始対象 $0$ あり**・有向（filtered） | 点対象 $\mathbf{1}$ あり（評価関手が表現可能） |
| **大域随伴列** | 3段：$\mathrm{colim}_{\mathbb{D}} \dashv \triangle \dashv \lim_{\mathbb{D}}$ | **4段**：$\mathrm{colim}_{\mathbb{N}} \dashv \triangle \dashv \mathrm{ev}_0 \dashv \nabla$ | **4段**：$\Pi_0 \dashv \mathrm{Disc} \dashv \Gamma \dashv \mathrm{Codisc}$ |
| **Flat（$\Box / \flat$）の役割** | 閉項軌道の抽出と深さごとの座標シフト回避 | 空文脈評価 $A(0)$ と閉項木走査の $O(1)$ スキップ | `parametric`：Bridge（関係）を Path（等号）に潰す |
| **Sharp（$\sharp$）の有無と意味** | **非存在**（絶対深さでの分岐を完全禁止） | **存在**（$n=0$ のみ保持・$n>0$ で $1$ に退化） | **存在**（`pointwise` ロック：Bridge 破壊・ad-hoc 多相） |
| **局所シフト様相** | 可逆な群 $\mathsf{sh}_k$ ($k \in \mathbb{Z}$) | 非可逆な内部随伴 $\mathsf{next}_k \dashv \mathsf{fresh}_k$ ($k \in \mathbb{N}$) | 区間変数束縛（RelDTT では関係次数階層） |

なお，非可述変種 $\mathbf{V}^{\mathrm{CC}}_{\mathrm{idx}}$ における帰納型なしのデータ構成（Church 自然数 $\mathsf{CNat}$，依存対 $\mathsf{CSig}$，内包的等号 $\mathrm{Id}$ の境界）は Level 版の第 6.3 節と完全に同型に成立し，特に閉コンビネータ `CNat`, `zero`, `succ`, `is_Nat` は index 版では素の構文木のまま全深さで完全一致し，`unbox` により走査コスト $O(1)$ で共有される．

### 6.2 実装アーキテクチャへの示唆（Syntax-Semantics 双対と NBE）

Level 版 $\mathbf{V}^\Pi + \mathcal{M}_{\mathbb{D}}$ と Index 版 $\mathbf{V}^\Pi_{\mathrm{idx}} + \mathcal{M}_{\mathbb{N}}$ の双対性は，現代の依存型処理系における **Normalization by Evaluation (NBE)** の二層構造と正確に対応している．

* **構文木・項記憶層としての $\mathbf{V}^\Pi_{\mathrm{idx}} + \mathbf{V}^\Pi_{\mathrm{idx},\Box}$**：閉項や大域定義が始点に依存せず完全に同一の木となるため，ハッシュコンシング（構造共有）やシリアライズに適しており，$\mathsf{unbox}^\Phi(C)$ が「自由変数上限 $= 0$」の型安全なマークとなって弱化・代入時の部分木走査を $O(1)$ で遮断する．
* **意味論的評価領域（Semantic Domain）としての $\mathbf{V}^\Pi + \mathcal{M}_{\mathbb{D}}$**：束縛を潜って環境を拡張しても既存の中立値（自由変数）の座標が一切変動しないため，評価中の文脈拡張がゼロコストになる．

両体系は構文ノードの先頭テレスコープ構造（`var`, `app`, `sort`, `pi`, `unbox`）と $\mathrm{mk\_pi}$ 平坦化を完全に共有しているため，Level 版の任意の整形式ノード $j^\Phi x_{\mathrm{lvl}}$（$x_{\mathrm{lvl}} < j + |\Phi|$）に対し，基点 $d_0 \in \mathbb{D}$ の選択すら要さず torsor の相対差
$$
y_{\mathrm{idx}} := (j + |\Phi| - 1) -_{\mathbb{D}} x_{\mathrm{lvl}} \in \mathbb{N}
$$
をとるだけで，木構造を一切変えることなく相互に同型変換できる．
