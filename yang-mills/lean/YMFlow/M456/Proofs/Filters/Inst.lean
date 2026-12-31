module

public import YMFlow.M456.Proofs.Filters.Spectral
public import YMFlow.M456.Proofs.Filters.Mats
public import YMFlow.M456.Proofs.Filters.Clauses
public import YMFlow.Lib.Taylor.Taylor03

/-!
# x.filters: the claims at one level `m` (13:176-178)

For a form `K` of the class (e.class) with `2‖K‖ ≤ Λ` on `ℓ²` and a polynomial `ψ` with `Xψ = 1 - χ`,
`|ψ| ≤ M` on `[0, Λ]`: the identity, the `ℓ²` bound and the weighted bound for `ψ(K)` on a local field
and for `ψ(𝒦)` on a local matrix.
-/

public section

noncomputable section

open Polynomial
open scoped ENNReal

namespace YMFlow.M456.Proofs.Filters

variable {N : ℕ} {K : Kern} {c ν Λ : ℝ}

theorem schurK_of_inClass (hIn : InClass c ν K) (hc : 0 < c) (hν : 0 < ν) : SchurK K c⁻¹ where
  symm := hIn.isSymm
  row := inClass_row hIn hν.le
  pos := inv_pos.mpr hc

/-- The claims for a local field. -/
theorem field_claims (hIn : InClass c ν K) (hc : 0 < c) (hν : 0 < ν) (hop : K.opNormL2 ≠ ⊤)
    (hΛ : 2 * K.opNormL2.toReal ≤ Λ) {ψ χ : ℝ[X]} (hX : X * ψ = 1 - χ) {m : ℕ} (hdeg : ψ.natDegree ≤ m)
    {M : ℝ} (hM : 0 ≤ M) (hψ : ∀ x, 0 ≤ x → x ≤ Λ → |ψ.eval x| ≤ M)
    (S₀ : Finset (Link ℤ)) (g : Field ℤ (Lie N)) (hg : ∀ e, e ∉ S₀ → g e = 0) {B : ℝ}
    (hgB : ∀ e, ‖g e‖ ≤ B) (z : Pt ℤ) (hdB : ∀ e ∈ S₀, (pdist e.1 z : ℝ) ≤ B) :
    K.act (polyKern K ψ g) = g - polyKern K χ g ∧
    ∑' e, ENNReal.ofReal (‖polyKern K ψ g e‖ ^ 2) ≤ ENNReal.ofReal (M ^ 2 * (S₀.card * B ^ 2)) ∧
    ∑' e, ENNReal.ofReal (Real.exp (ν * pdist e.1 z) * ‖polyKern K ψ g e‖) ≤
      ENNReal.ofReal ((∑ n ∈ ψ.support, |ψ.coeff n|) * max 1 c⁻¹ ^ m) *
        ENNReal.ofReal (S₀.card * (Real.exp (ν * B) * B)) := by
  have hS := schurK_of_inClass hIn hc hν
  have hkb : KBound K c⁻¹ := ⟨fun e f => entry_le_of_enorm hS.pos.le (hS.row e) f, fun f => hS.col f⟩
  have hgL : g ∈ L1sub (Link ℤ) (Lie N) :=
    summable_of_ne_finset_zero (s := S₀) fun e he => by rw [hg e he, norm_zero]
  refine ⟨hkb.identity hX hgL, ?_, ?_⟩
  · refine (l2_polyApply_le (k := K) hIn.isSymm (fun e => real_of_enorm hS.pos.le (hS.row e)) hS.pos.le
      (inClass_psd hIn hc) ENNReal.toReal_nonneg (sec_bound_of_opNorm hop) ψ hM (fun x hx0 hx => ?_)
      S₀ g hg).trans ?_
    · exact hψ x hx0 (hx.trans (by linarith [ENNReal.toReal_nonneg (a := K.opNormL2)]))
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (l2_local S₀ g hgB) (sq_nonneg M))
  · refine (wsum_poly K ν (fun e => (pdist e.1 z : ℝ)) (inv_pos.mpr hc).le (fun f => ?_) ψ hdeg g).trans ?_
    · calc ∑' e, ENNReal.ofReal (Real.exp (ν * pdist e.1 z)) * ‖K e f‖ₑ
          ≤ ∑' e, ENNReal.ofReal (Real.exp (ν * pdist f.1 z)) *
              (ENNReal.ofReal (Real.exp (ν * ldist e f)) * ‖K e f‖ₑ) := by
            refine ENNReal.tsum_le_tsum fun e => ?_
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            gcongr
            have := pdist_triangle e.1 f.1 z
            simp only [ldist]
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : pdist e.1 z ≤ pdist f.1 z + pdist e.1 f.1))
              hν.le
        _ = ENNReal.ofReal (Real.exp (ν * pdist f.1 z)) *
              ∑' e, ENNReal.ofReal (Real.exp (ν * ldist e f)) * ‖K e f‖ₑ := ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (Real.exp (ν * pdist f.1 z)) * ENNReal.ofReal c⁻¹ := by
            gcongr; exact inClass_wcol hIn f
        _ = _ := mul_comm _ _
    · gcongr
      exact wsum_local ν hν.le _ S₀ g hg hgB hdB

/-- The claims for a local matrix. -/
theorem mat_claims (hIn : InClass c ν K) (hc : 0 < c) (hν : 0 < ν) (hop : K.opNormL2 ≠ ⊤)
    (hΛ : 2 * K.opNormL2.toReal ≤ Λ) {ψ χ : ℝ[X]} (hX : X * ψ = 1 - χ) {m : ℕ} (hdeg : ψ.natDegree ≤ m)
    {M : ℝ} (hM : 0 ≤ M) (hψ : ∀ x, 0 ≤ x → x ≤ Λ → |ψ.eval x| ≤ M)
    (S₀ : Finset (Lib.Taylor.Slot N × Lib.Taylor.Slot N)) (q : LMat N) (hq : ∀ xy, xy ∉ S₀ → q xy.1 xy.2 = 0) {B : ℝ}
    (hqB : ∀ xy : Lib.Taylor.Slot N × Lib.Taylor.Slot N, |q xy.1 xy.2| ≤ B) (z : Pt ℤ)
    (hdB : ∀ xy ∈ S₀, ((max (pdist xy.1.1.1 z) (pdist xy.2.1.1 z) : ℕ) : ℝ) ≤ B) :
    calK K (polyCalK K ψ q) = q - polyCalK K χ q ∧
    ∑' xy : Lib.Taylor.Slot N × Lib.Taylor.Slot N, ENNReal.ofReal (|polyCalK K ψ q xy.1 xy.2| ^ 2) ≤
      ENNReal.ofReal (M ^ 2 * (S₀.card * B ^ 2)) ∧
    ∑' xy : Lib.Taylor.Slot N × Lib.Taylor.Slot N, ENNReal.ofReal (Real.exp (ν * ((max (pdist xy.1.1.1 z) (pdist xy.2.1.1 z) : ℕ) : ℝ)) *
        |polyCalK K ψ q xy.1 xy.2|) ≤
      ENNReal.ofReal ((∑ n ∈ ψ.support, |ψ.coeff n|) * max 1 (2 * c⁻¹) ^ m) *
        ENNReal.ofReal (S₀.card * (Real.exp (ν * B) * B)) := by
  have hS := schurK_of_inClass hIn hc hν
  have hkb := calKk_kbound (N := N) hS
  have hqL : toPairs q ∈ L1sub (Lib.Taylor.Slot N × Lib.Taylor.Slot N) ℝ :=
    summable_of_ne_finset_zero (s := S₀) fun xy hxy => by
      show ‖q xy.1 xy.2‖ = 0; rw [hq xy hxy, norm_zero]
  have hP := toPairs_polyCalK hS hqL ψ
  have hpt : ∀ xy : Lib.Taylor.Slot N × Lib.Taylor.Slot N, polyCalK K ψ q xy.1 xy.2 = polyApply ψ (kact (calKk K)) (toPairs q) xy :=
    fun xy => congrFun hP xy
  refine ⟨calK_identity hS hqL hX, ?_, ?_⟩
  · rw [show (∑' xy : Lib.Taylor.Slot N × Lib.Taylor.Slot N, ENNReal.ofReal (|polyCalK K ψ q xy.1 xy.2| ^ 2)) =
        ∑' xy : Lib.Taylor.Slot N × Lib.Taylor.Slot N, ENNReal.ofReal (‖polyApply ψ (kact (calKk K)) (toPairs q) xy‖ ^ 2) from
        tsum_congr fun xy => by rw [hpt, Real.norm_eq_abs]]
    refine (l2_polyApply_le (k := calKk K) (calKk_symm hS)
      (fun a => real_of_enorm (by linarith [hS.pos]) (calKk_row hS a)) (by linarith [hS.pos])
      (calKk_psd (inClass_psd hIn hc)) (L := 2 * K.opNormL2.toReal) (by positivity)
      (calKk_bd (sec_bound_of_opNorm hop)) ψ hM (fun x hx0 hx => hψ x hx0 (hx.trans hΛ))
      S₀ (toPairs q) hq).trans ?_
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg M))
    exact l2_local S₀ (toPairs q) fun xy => by rw [Real.norm_eq_abs]; exact hqB xy
  · rw [show (∑' xy : Lib.Taylor.Slot N × Lib.Taylor.Slot N, ENNReal.ofReal (Real.exp (ν * ((max (pdist xy.1.1.1 z)
        (pdist xy.2.1.1 z) : ℕ) : ℝ)) * |polyCalK K ψ q xy.1 xy.2|)) = ∑' xy : Lib.Taylor.Slot N × Lib.Taylor.Slot N,
        ENNReal.ofReal (Real.exp (ν * ((max (pdist xy.1.1.1 z) (pdist xy.2.1.1 z) : ℕ) : ℝ)) *
          ‖polyApply ψ (kact (calKk K)) (toPairs q) xy‖) from
        tsum_congr fun xy => by rw [hpt, Real.norm_eq_abs]]
    refine (wsum_poly (calKk K) ν (fun xy : Lib.Taylor.Slot N × Lib.Taylor.Slot N => ((max (pdist xy.1.1.1 z) (pdist xy.2.1.1 z) : ℕ) : ℝ))
      (by positivity) (calKk_wcol hν.le (inv_pos.mpr hc).le z (inClass_wcol hIn)) ψ hdeg (toPairs q)).trans ?_
    gcongr
    exact wsum_local ν hν.le _ S₀ (toPairs q) hq (fun xy => by rw [Real.norm_eq_abs]; exact hqB xy) hdB

end YMFlow.M456.Proofs.Filters
