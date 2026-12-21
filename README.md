# v-ln-dtt

直交 2 軸区間束縛様相依存型理論 $\mathbf{V}^\Pi_{\mathrm{LN},\Box} + \mathcal{M}_{\mathbb{D} \times \mathbb{N}}$（非 fibrant 有界宇宙レベル・強累積 Russell 宇宙付き）の Rocq 9.1 形式化と理論仕様書。

外側の自由パラメータを順序付き $\mathbb{Z}$-torsor $\mathbb{D}$（de Bruijn level 軸）、内側の局所束縛変数を自然数 $\mathbb{N}$（de Bruijn index 軸）に直交分離し、`abs` なし・$\alpha$ 同値なし・独立 $(\xi)$ 規則なしの構文代数上で 4 モード前層モデル・2 段階 $O(1)$ 走査スキップ封印（`TLc` / `TUnbox`）・非 fibrant 有界レベル束縛（`0 < u`）・強累積 Russell 宇宙（`Cumul`）・合流性・主語簡約・構文＝意味モード対応を公理ゼロで機械検証している。

## 構成

| パス | 役割 |
| --- | --- |
| [theories/Torsor.v](theories/Torsor.v) | 順序付き $\mathbb{Z}$-torsor $\mathbb{D}$ と切り捨て減算の Galois 接続 |
| [theories/Modalities.v](theories/Modalities.v) | 4 モード $\{\mathsf{G}, \mathsf{L}, \mathsf{B}, \mathsf{O}\}$ の 2 圏 $\mathcal{M}_{\mathbb{D} \times \mathbb{N}}$、前層随伴、様相則、Artin gluing |
| [theories/Syntax.v](theories/Syntax.v) | `abs`-free 2 軸構文（`TLvl` / `TUOp` による `0`, `ω`, `k⁺`, `U k`, `Level< u`）、2 段階封印（`TLc` / `TUnbox`）、Index/Level シフト・代入、`open_at` / `close_at` 双方向逆 |
| [theories/Reduction.v](theories/Reduction.v) | 並列簡約 `pstep`、Tait–Martin-Löf 合流性、Church–Rosser、$\Pi$・`TLvl`・`TUOp` 単射性 |
| [theories/Typing.v](theories/Typing.v) | 独立順序数前順序 `LvlWf`/`LvlLe`/`LvlLt`（$\omega \cdot 2$）、2 規則 `Cumul`、非 fibrant ドメイン `WfDomAt`、10 規則 `HasType` / `DefEq`、軸間同型、型妥当性、主語簡約、$n=0$ ゼロシフト $(\eta)$、有界レベル多相恒等関数と自己適用（`I_poly_bounded`, `I_poly_self_app`）、`no_self_universe` |
| [theories/Metatheory.v](theories/Metatheory.v) | 構文前層 `SyntaxModeM` 上の様相＝構文不変条件対応と全 119 主要定理の `Print Assumptions` 検査 |
| [docs/modal_dependent_v_ln_type_theory.md](docs/modal_dependent_v_ln_type_theory.md) | 直交 2 軸統合体系 $\mathbf{V}^\Pi_{\mathrm{LN},\Box} + \mathcal{M}_{\mathbb{D} \times \mathbb{N}}$ の理論仕様書（本形式化の正本） |
| [docs/modal_dependent_v_type_theory.md](docs/modal_dependent_v_type_theory.md) | de Bruijn level 単一軸版 $\mathbf{V}^\Pi + \mathcal{M}_{\mathbb{D}}$ の理論仕様書 |
| [docs/modal_dependent_v_index_type_theory.md](docs/modal_dependent_v_index_type_theory.md) | de Bruijn index 単一軸版 $\mathbf{V}^\Pi_{\mathrm{idx}} + \mathcal{M}_{\mathbb{N}}$ の理論仕様書 |

基礎となる型なし $\mathbf{V}$ 体系の一次資料（佐藤雅彦・中野圭介「$\lambda$ 計算の代数と幾何」, TPP 2024）は [`archives/v-ln-dtt/Algebra_and_Geometry_of_lambda-calculus.md`](../../../archives/v-ln-dtt/Algebra_and_Geometry_of_lambda-calculus.md) に保管している。

## 検証

```sh
sh verify.sh          # クリーン再構築 + rocq-proof audit/verify (--kernel --strict) + rocq check 公理ゼロ検査
sh verify.sh --fast   # 増分キャッシュを利用した同検査
```
