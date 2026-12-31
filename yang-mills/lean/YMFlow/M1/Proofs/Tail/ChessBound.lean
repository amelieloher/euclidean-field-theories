module

public import YMFlow.M1.Proofs.Tail.Chess
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Misc.Misc04

/-!
# The chessboard bound (helper of Tail, Steps 2-3)

`E_ν[∏_x F(U^{Θ_x})] ≤ E_{μ_m}[exp(κ Σ_q ψ)] ≤ X`, and Statement 5.3 (with Statement 5.2 for the
reflection positivity of Wilson's law) gives `E_{μ_m}[G_{p₀}] ≤ X^{(ℓ/L₀)^4}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace YMFlow.M1.Tail

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} (F : Flow K)

/-- `E_ν[∏_x F(U^{Θ_x})] ≤ X`. -/
theorem chess_rhs (hJ : _root_.YMFlow.Joint.Stmt N ε K) (hR : _root_.YMFlow.Realise.Stmt N ε K)
    {m : ℕ} (hm : F.Def m) {κ τ : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) {h₀ M : ℕ}
    (hside : (F.side 0 : ℕ) = 2 * M * (K.b ^ m * (2 * h₀ + 1))) (hh : 3 * K.R₀ + 9 ≤ 2 * h₀)
    (ij : {ij : Dir × Dir // ij.1 < ij.2}) {X : ℝ} (hX : 0 ≤ X)
    (hmom : ∫⁻ V, ENNReal.ofReal (Real.exp (κ * psum τ V)) ∂(F.law m hm) ≤ ENNReal.ofReal X) :
    ∫ U, ∏ x : Dir → Fin (2 * M), fr F m hm κ τ (basePt (F.side m) h₀, ij)
        ((chessSym (K.b ^ m * (2 * h₀ + 1)) x).pull U) ∂(wilsonLaw (F.side 0) (F.βs 0)) ≤ X := by
  have hG := ((hJ.2 F).1 m hm).2.2.2
  set p₀ : Plaq (Torus (F.side m)) := (basePt (F.side m) h₀, ij)
  set Q : (Dir → Fin (2 * M)) → Plaq (Torus (F.side m)) := fun x => Lib.Misc.qPlaq (chessSym (2 * h₀ + 1) x) p₀
  have hfun : (fun U => ∏ x : Dir → Fin (2 * M), fr F m hm κ τ p₀
      ((chessSym (K.b ^ m * (2 * h₀ + 1)) x).pull U)) =
      fun U => (∏ x, fq F m hm κ τ (Q x) U).toReal := by
    funext U
    rw [ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun x _ => ?_
    unfold fr
    rw [← chessSym_lift F m hm (2 * h₀ + 1) x, fq_pull F hR.2.1 hG κ τ p₀ rfl U]
  obtain ⟨-, h2R, -⟩ := rad_bounds hR.1 m hh
  have hdisj : ∀ x x', x ≠ x' → ∀ z, pdist z (F.attachPt m (Q x).1) ≤ Lib.Misc.rad K m + K.b ^ m →
      pdist z (F.attachPt m (Q x').1) ≤ Lib.Misc.rad K m + K.b ^ m → False := by
    intro x x' hne z hz hz'
    rw [attachPt_chess F hm] at hz hz'
    exact balls_disjoint hside h2R hne _ _ (delta_bounds h₀ x ij) (delta_bounds h₀ x' ij) z hz hz'
  have hmeas : Measurable fun U => ∏ x, fq F m hm κ τ (Q x) U :=
    Finset.measurable_prod _ fun x _ => measurable_fq F hG κ τ (Q x)
  rw [hfun, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun U => ENNReal.toReal_nonneg)
    hmeas.ennreal_toReal.aestronglyMeasurable]
  have hle : ∫⁻ U, ENNReal.ofReal (∏ x, fq F m hm κ τ (Q x) U).toReal
      ∂(wilsonLaw (F.side 0) (F.βs 0)) ≤ ENNReal.ofReal X :=
    calc _ ≤ ∫⁻ U, ∏ x, fq F m hm κ τ (Q x) U ∂(wilsonLaw (F.side 0) (F.βs 0)) :=
          lintegral_mono fun U => ENNReal.ofReal_toReal_le
      _ ≤ ∫⁻ U, ∫⁻ y, ENNReal.ofReal (Real.exp (κ * psum τ (F.chainU m hm y)))
            ∂(F.chainFrom m U) ∂(wilsonLaw (F.side 0) (F.βs 0)) :=
          lintegral_mono fun U => prod_fq_le F hR.1 hG hκ hτ Q hdisj U
      _ = ∫⁻ V, ENNReal.ofReal (Real.exp (κ * psum τ V)) ∂(F.law m hm) :=
          (lintegral_law F hJ hm (measurable_psumExp κ τ)).symm
      _ ≤ ENNReal.ofReal X := hmom
  calc _ ≤ (ENNReal.ofReal X).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = X := ENNReal.toReal_ofReal hX

theorem lintegral_gq_ne_top (hJ : _root_.YMFlow.Joint.Stmt N ε K) {m : ℕ} (hm : F.Def m) {κ : ℝ}
    (hκ : 0 ≤ κ) (τ : ℝ) (q : Plaq (Torus (F.side m))) :
    ∫⁻ V, gq κ τ q V ∂(F.law m hm) ≠ ∞ := by
  haveI := Lib.Gaussian.law_prob hJ F m hm
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (Real.exp (κ * 4))) ENNReal.ofReal_ne_top ?_
  calc ∫⁻ V, gq κ τ q V ∂(F.law m hm) ≤ ∫⁻ _V, ENNReal.ofReal (Real.exp (κ * 4)) ∂(F.law m hm) :=
        lintegral_mono fun V => gq_le hκ τ q V
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- Statement 5.3 applied to `F_{p₀}`: `E_{μ_m}[G_{p₀}] ≤ X^{(ℓ/L₀)^4}`. -/
theorem chess_bound (hJ : _root_.YMFlow.Joint.Stmt N ε K) (hR : _root_.YMFlow.Realise.Stmt N ε K)
    (hS : _root_.YMFlow.SiteRP.Stmt N) (hC : _root_.YMFlow.Chessboard.Stmt N)
    {m : ℕ} (hm : F.Def m) {κ τ : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) {h₀ M : ℕ} (hM : 0 < M)
    (hside : (F.side 0 : ℕ) = 2 * M * (K.b ^ m * (2 * h₀ + 1))) (hh : 3 * K.R₀ + 9 ≤ 2 * h₀)
    (ij : {ij : Dir × Dir // ij.1 < ij.2}) {X : ℝ} (hX : 0 ≤ X)
    (hmom : ∫⁻ V, ENNReal.ofReal (Real.exp (κ * psum τ V)) ∂(F.law m hm) ≤ ENNReal.ofReal X) :
    ∫⁻ V, gq κ τ (basePt (F.side m) h₀, ij) V ∂(F.law m hm) ≤
      ENNReal.ofReal (X ^ ((((K.b ^ m * (2 * h₀ + 1) : ℕ) : ℝ) / ((F.side 0 : ℕ) : ℝ)) ^ 4)) := by
  haveI := isProbabilityMeasure_wilsonLaw N (F.side 0) (F.βs 0)
  set ℓ := K.b ^ m * (2 * h₀ + 1) with hℓ
  have hB : 0 < K.b ^ m := Nat.pow_pos (by have := K.three_le_b; omega)
  have hℓ0 : 0 < ℓ := Nat.mul_pos hB (by omega)
  have h4 : 4 ≤ (F.side 0 : ℕ) := by
    rw [hside]
    have : 2 * h₀ + 1 ≤ ℓ := Nat.le_mul_of_pos_left _ hB
    have h2 : 2 ≤ 2 * M := by omega
    calc 4 ≤ 2 * ℓ := by omega
      _ ≤ 2 * M * ℓ := Nat.mul_le_mul_right _ h2
  have heven : Even (F.side 0 : ℕ) := ⟨M * ℓ, by rw [hside]; ring⟩
  have hrefl : ∀ (i : Dir) (k : ℤ), _root_.YMFlow.Chessboard.Reflective ℓ (wilsonLaw (N := N) (F.side 0) (F.βs 0)) i k :=
    fun i k => by
      have h := hS (F.side 0) h4 heven (F.βs 0) i (k * ℓ)
      exact ⟨h.2, fun F' hb hd => (h.1 F' hb hd).2⟩
  have hch := hC (F.side 0) ℓ M hℓ0 hM hside _ inferInstance hrefl
    (fr F m hm κ τ (basePt (F.side m) h₀, ij)) (fr_boundedBorel F hJ hm hκ τ _)
    (fun U => ENNReal.toReal_nonneg) (fr_dependsOn F hJ hR.1 hm κ τ hM hside hh ij)
  rw [chess_lhs F hJ hm hκ τ] at hch
  have hrhs := chess_rhs F hJ hR hm hκ hτ hside hh ij hX hmom
  have hint : 0 ≤ ∫ U, ∏ x : Dir → Fin (2 * M), fr F m hm κ τ (basePt (F.side m) h₀, ij)
      ((chessSym ℓ x).pull U) ∂(wilsonLaw (F.side 0) (F.βs 0)) :=
    integral_nonneg fun U => Finset.prod_nonneg fun x _ => ENNReal.toReal_nonneg
  have hfin := hch.trans (Real.rpow_le_rpow hint hrhs (by positivity))
  rw [← ENNReal.ofReal_toReal (lintegral_gq_ne_top F hJ hm hκ τ _)]
  exact ENNReal.ofReal_le_ofReal hfin

end YMFlow.M1.Tail
