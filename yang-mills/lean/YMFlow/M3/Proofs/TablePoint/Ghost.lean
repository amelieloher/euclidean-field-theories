module

public import YMFlow.M3.Proofs.TablePoint.Graph
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public import YMFlow.Lib.Ward.Ward05

/-!
# x.table.point, helper: the ghost lines and the ghost graphs

`N̊_R^* = D^{(1)}S̊_R`, `N̊_R = D^{(2)}S̊_R`, `N̊^χ` and `(N̊^χ)*` (with `(ad_X)ᵀ = -ad_X`) are represented by Comp's `nStar`,
`nRow`, `nChi (-1)`, `nChi 1`; hence the unchanged and the varied ghost graphs.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TablePoint

open YMFlow YMFlow.M3.Table

open scoped ContDiff

variable {N : ℕ} {χ : ℝ → ℝ} {R : ℝ} {x : Dir → ℝ}

theorem zrep_nStar (χ : ℝ → ℝ) (hR : 0 < R) (hx : x ∈ U0) (X : Lie N) (i : Fin 4) :
    ZRep X (envOf χ R x) (fun t => NcircStar X t R i x) (nStar i) :=
  zrep_d1 hx (peval_perpP χ R x) (fun t => Scirc_zp X t R) (fun _ _ => rfl) i
    (fun n => jet_Sc χ R (some i) none hR hx n)

theorem zrep_nRow (χ : ℝ → ℝ) (hR : 0 < R) (hx : x ∈ U0) (X : Lie N) (i : Fin 4) :
    ZRep X (envOf χ R x) (fun t => Ncirc X t R i x) (nRow i) :=
  zrep_d2 hx (peval_perpP χ R x) (fun t => Scirc_zp X t R) (fun _ _ => rfl) i
    (fun n => jet_Sc χ R none (some i) hR hx n)

theorem zrep_gVal (χ : ℝ → ℝ) (hR : 0 < R) (hx : x ∈ U0) (X : Lie N) (a b : Fin 4) :
    ZRep X (envOf χ R x) (fun t => Gcirc X t R a b x) (gVal a b) :=
  zrep_val hx (fun t => Gcirc_zp X t R a b) (fun n => jet_Gc χ R none none hR hx a b n)

theorem zrep_gChiVal (hχ : ContDiff ℝ ∞ χ) (hx : x ∈ U0) (X : Lie N) (a b : Fin 4) :
    ZRep X (envOf χ R x) (fun t => GchiCirc χ X t R a b x) (gChiVal a b) :=
  zrep_val hx (fun t => GchiCirc_zp X t R χ a b) (fun n => jet_Gh R none none hχ hx a b n)

theorem esq_perpV (y : Dir → ℝ) : esq (perpV y) = y 0 * y 0 + y 1 * y 1 := by
  rw [esq_eq]
  simp [perpV_eq]
  ring

/-- The coefficients of `4π²N̊^χ` (`e = -1`) and of its adjoint (`e = 1`). -/
def nhF (χ : ℝ → ℝ) (R : ℝ) (x : Dir → ℝ) (e : ℝ) (j : Dir) : ℕ → ℝ
  | 1 => (6 * kF χ R 1 x + 2 * (esq x * kF χ R 2 x)) * perpV x j
  | 2 => e / 2 * (kF χ R 1 x * esq (perpV x) * x j)
  | _ => 0

theorem Nchi_zp (hx : x ∈ U0) (X : Lie N) (t : ℝ) (j : Dir) :
    NchiCirc χ X t R j x = Lib.Laplace.kap • ((nhF χ R x (-1) j 1) • zfrak X t + (nhF χ R x (-1) j 2) • (zfrak X t * zfrak X t)) := by
  have h0 := (esq_pos hx).ne'
  have c1 : (esq x)⁻¹ * ((6 * chiBr χ R 1 x + 2 * chiBr χ R 2 x) * perpV x j) = nhF χ R x (-1) j 1 := by
    simp only [chiBr_eq, nhF]
    field_simp
  have c2 : -((esq x)⁻¹ * (chiBr χ R 1 x * esq (perpV x) * x j / 2)) = nhF χ R x (-1) j 2 := by
    simp only [chiBr_eq, nhF]
    field_simp
  rw [← c1, ← c2, NchiCirc, Lib.Laplace.kap]
  module

theorem kF_neg (q : ℕ) (y : Dir → ℝ) : kF χ R q (-y) = kF χ R q y := by simp only [kF, Lib.Ward.esq_neg]

theorem NchiStar_zp (hx : x ∈ U0) (X : Lie N) (t : ℝ) (j : Dir) :
    NchiStar χ X t R j x = Lib.Laplace.kap • ((nhF χ R x 1 j 1) • zfrak X t + (nhF χ R x 1 j 2) • (zfrak X t * zfrak X t)) := by
  have hx' : -x ∈ U0 := fun h => hx (neg_eq_zero.mp h)
  have hz : (zfrak X t).transpose = -zfrak X t := by
    simp only [zfrak, Matrix.transpose_smul, Lib.SUChart.adMat_transpose, smul_neg]
  have n1 : nhF χ R (-x) (-1) j 1 = -nhF χ R x 1 j 1 := by
    simp only [nhF, Lib.Ward.esq_neg, kF_neg, Lib.Ward.perpV_neg, Pi.neg_apply]
    ring
  have n2 : nhF χ R (-x) (-1) j 2 = nhF χ R x 1 j 2 := by
    simp only [nhF, Lib.Ward.esq_neg, kF_neg, Lib.Ward.perpV_neg, Pi.neg_apply]
    ring
  rw [NchiStar, Nchi_zp hx' X t j, n1, n2, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_mul, hz, neg_mul_neg]
  module

theorem peval_r2 (χ : ℝ → ℝ) (R : ℝ) (x : Dir → ℝ) : peval (envOf χ R x) r2P = esq x := by
  rw [peval_r2P, r2E, esq_eq]
  have h := envOf_x χ R x
  have h0 : envOf χ R x 0 = x 0 := h 0
  have h1 : envOf χ R x 1 = x 1 := h 1
  have h2 : envOf χ R x 2 = x 2 := h 2
  have h3 : envOf χ R x 3 = x 3 := h 3
  rw [h0, h1, h2, h3]
  ring

theorem peval_pp (χ : ℝ → ℝ) (R : ℝ) (x : Dir → ℝ) : peval (envOf χ R x) pp = esq (perpV x) := by
  have h0 : envOf χ R x 0 = x 0 := envOf_x χ R x 0
  have h1 : envOf χ R x 1 = x 1 := envOf_x χ R x 1
  rw [esq_perpV]
  simp only [ud_pp, peval_padd, peval_pmul, peval_xP _ 0 (by norm_num), peval_xP _ 1 (by norm_num), h0, h1]

theorem zrep_of_nhF (X : Lie N) (e : ℚ) (j : Fin 4) {L : ℝ → LieEnd N}
    (hL : ∀ t, L t = Lib.Laplace.kap • ((nhF χ R x e j 1) • zfrak X t + (nhF χ R x e j 2) • (zfrak X t * zfrak X t))) :
    ZRep X (envOf χ R x) L (nChi e j) := by
  refine ⟨nhF χ R x e j, fun t => ?_, ?_, ?_, ?_⟩
  · rw [hL t]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, nhF, pow_one, sq]
    module
  · simp [ud_nChi, nhF]
  · simp only [ud_nChi, nhF, peval_pmul, peval_padd, peval_psmul, peval_pvar _ 6 (by norm_num : 6 < 9),
      peval_pvar _ 7 (by norm_num : 7 < 9), envOf_6, envOf_7, peval_r2, peval_perpP]
    push_cast
    ring
  · simp only [ud_nChi, nhF, peval_pmul, peval_psmul, peval_pvar _ 6 (by norm_num : 6 < 9), envOf_6, peval_pp,
      peval_xP _ _ j.isLt, envOf_x]
    push_cast
    ring

theorem zrep_nChi (hx : x ∈ U0) (X : Lie N) (j : Fin 4) :
    ZRep X (envOf χ R x) (fun t => NchiCirc χ X t R j x) (nChi (-1) j) :=
  zrep_of_nhF X (-1) j fun t => by
    push_cast
    exact Nchi_zp hx X t j

theorem zrep_nChiStar (hx : x ∈ U0) (X : Lie N) (j : Fin 4) :
    ZRep X (envOf χ R x) (fun t => NchiStar χ X t R j x) (nChi 1 j) :=
  zrep_of_nhF X 1 j fun t => by
    push_cast
    exact NchiStar_zp hx X t j

variable (hC : YMFlow.M3.Colour.Stmt N) (hN : 2 ≤ N) {X : Lie N} (hX : ‖X‖ = 1)
include hC hN hX

/-- The unchanged ghost graph. -/
theorem ghost_unchanged_eq (χ : ℝ → ℝ) (hR : 0 < R) (hx : x ∈ U0) :
    Ngraph x (fun t => NcircStar X t R) (fun t => Gcirc X t R) (fun t => Ncirc X t R) =
      4 * (N : ℝ) ^ 4 * Lib.Laplace.kap ^ 3 * peval (envOf χ R x) ghostUnchanged :=
  Ngraph_eq hC hN hX (zrep_nStar χ hR hx X) (zrep_gVal χ hR hx X) (zrep_nRow χ hR hx X)

/-- The sum of the three varied ghost graphs. -/
theorem ghost_varied_eq (hχ : ContDiff ℝ ∞ χ) (hR : 0 < R) (hx : x ∈ U0) :
    Ngraph x (fun t => NchiStar χ X t R) (fun t => Gcirc X t R) (fun t => Ncirc X t R) +
      Ngraph x (fun t => NcircStar X t R) (fun t => GchiCirc χ X t R) (fun t => Ncirc X t R) +
      Ngraph x (fun t => NcircStar X t R) (fun t => Gcirc X t R) (fun t => NchiCirc χ X t R) =
      4 * (N : ℝ) ^ 4 * Lib.Laplace.kap ^ 3 * peval (envOf χ R x) ghostVaried := by
  rw [Ngraph_eq hC hN hX (zrep_nChiStar hx X) (zrep_gVal χ hR hx X) (zrep_nRow χ hR hx X),
    Ngraph_eq hC hN hX (zrep_nStar χ hR hx X) (zrep_gChiVal hχ hx X) (zrep_nRow χ hR hx X),
    Ngraph_eq hC hN hX (zrep_nStar χ hR hx X) (zrep_gVal χ hR hx X) (zrep_nChi hx X)]
  simp only [ud_ghostVaried, peval_padd]
  ring

end YMFlow.M3.Proofs.TablePoint
