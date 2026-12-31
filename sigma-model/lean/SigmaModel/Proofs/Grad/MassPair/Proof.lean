module

public import SigmaModel.Statements.Grad.Velocity
import SigmaModel.Proofs.Grad.MassPair.Normalization
import SigmaModel.Proofs.Grad.MassPair.Integration
import SigmaModel.Proofs.Grad.PathEstimates.Proof
import SigmaModel.Proofs.Compact.LocalCentres.Decay
import SigmaModel.Proofs.Compact.Margins.Grid

/-!
# GradVelocityMassPair
Signed cancellation and the transported mass inequality, P2:L3382–3415.
-/

public section

namespace SigmaModel

open Compact Grad Stiff MeasureTheory

noncomputable section

namespace GradVelocityMassPair

private theorem mass_transport {g : Grid} {d : ℕ} {b c : ℝ}
    (P : Matrix g.X g.Y ℝ) (W C : Matrix g.X g.X ℝ) (W' : Matrix g.Y g.Y ℝ)
    (hL : g.L ≠ 0) (hP : ∀ x, ∑ Y, P x Y = 1)
    (h : GradWeightTransport g (d+1) b c P C W W') (w : g.Y → Amb (d+1)) :
    let k := (d-1 : ℝ)*b⁻¹
    (∑ x, rowMass W x * ∑ Y, P x Y * ‖w Y‖^2) +
      (∑ x, k * covarianceDensity W C x * ‖w (g.index x)‖^2) ≤
      (g.L : ℝ)^2 * (lambda (d+1) b c * ∑ Y, rowMass W' Y * ‖w Y‖^2) := by
  classical
  intro k
  let f (Y : g.Y) := ‖w Y‖^2
  have hL' : (g.L : ℝ) ≠ 0 := by exact_mod_cast hL
  have hr (x y : g.X) : (∑ Y, ∑ Z, P x Y * P y Z * f Y) = ∑ Y, P x Y * f Y := by
    simp_rw [mul_right_comm (P x _) (P y _), ← Finset.mul_sum, hP, mul_one]
  have hmass :
      (∑ x, rowMass W x * ∑ Y, P x Y * f Y) =
        (g.L : ℝ)^2 * ∑ Y, rowMass (pushWeight g.L P W) Y * f Y := by
    have he := sum_pushWeight g.L hL P W (fun Y _ => f Y)
    simp_rw [hr] at he
    simp only [← Finset.sum_mul, rowMass] at he ⊢
    exact he
  have hcov : (∑ x, k * covarianceDensity W C x * f (g.index x)) =
      (g.L : ℝ)^2 * ∑ Y, (k * sigma g W C Y) * f Y := by
    rw [← Finset.sum_fiberwise Finset.univ g.index, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    change (∑ x ∈ g.block Y, k * covarianceDensity W C x * f (g.index x)) = _
    rw [show (∑ x ∈ g.block Y, k * covarianceDensity W C x * f (g.index x)) =
      ∑ x ∈ g.block Y, k * covarianceDensity W C x * f Y by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [show g.index x = Y from (Finset.mem_filter.mp hx).2]]
    simp only [sigma, covarianceDensity, ← Finset.sum_mul, ← Finset.mul_sum]
    field_simp
    simp only [show ∀ x, rowMass W x * C x x * 2 = 2 * rowMass W x * C x x by
      intro x; ring]
    ring
  change (∑ x, rowMass W x * ∑ Y, P x Y * f Y) +
    (∑ x, k * covarianceDensity W C x * f (g.index x)) ≤
      (g.L : ℝ)^2 * (lambda (d+1) b c * ∑ Y, rowMass W' Y * f Y)
  rw [hmass, hcov, ← mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Y _ => ?_) (sq_nonneg _)
  have he := h.2.2.2.2.2 Y
  have hk : k * sigma g W C Y = (((d+1 : ℕ) : ℝ)-2) * sigma g W C Y / b := by
    simp only [Nat.cast_add, Nat.cast_one, k]
    ring
  rw [hk, ← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

private theorem prediction_budget {a ε B : ℝ} (hB : 0 < B) (hr : 4*ε < a) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (g : Grid) φ (A : Matrix g.X g.X ℝ),
      g.PredictionBound φ A a B → ∀ x,
      ∑ Y, |g.P φ A x Y| * Real.exp (4*ε*siteDist (g.index x) Y) ≤ K := by
  obtain ⟨K, hK, he⟩ := CompactLocalCentres.exp_siteDist_sum (a := a-4*ε) (by linarith)
  refine ⟨1+B*K, by linarith [mul_nonneg hB.le (show 0 ≤ K by linarith)], ?_⟩
  intro g φ A hP x
  calc
    _ ≤ ∑ Y, B * Real.exp (-(a-4*ε)*siteDist (g.index x) Y) := by
      refine Finset.sum_le_sum fun Y _ => ?_
      have hnon : 0 ≤ (g.L : ℝ) *
        |g.P φ A (x + step g.fine g.fine 0) Y - g.P φ A x Y| := by positivity
      have h := (le_add_of_nonneg_right hnon).trans (hP x Y 0)
      refine (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      linarith [mul_le_mul_of_nonneg_left (he g.coarse (g.index x)) hB.le]

private theorem scales_small {g : Grid} {d : ℕ} {α τ A : ℝ}
    (D : ConditionalData g d) (V : Config g.Y (d+1)) (hb : 4 ≤ D.b)
    (hA : ∀ x, edgeAverage α (Bg.ambientConfig V) (g.index x) ≤ A*τ)
    (hτ : A*τ ≤ 1/2) (x : g.X) : localScale D α V x ≤ 1 := by
  have hb' : 0 ≤ D.b := by linarith
  have hsq := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow] at hsq
  have h4 : (4:ℝ) ^ (1/2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4] at hsq
  have hpow : D.b ^ (-(1/2 : ℝ)) ≤ 1/2 := by
    rw [Real.rpow_neg hb', inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hsq
  unfold localScale
  linarith [hA x]

/-- P2:L3413–3415 from the velocity expansion. -/
theorem proof_of (hexp : GradVelocityExpansion.Stmt) : GradVelocityMassPair.Stmt := by
  intro d L hd hL trunc M M' p a B γ csp aW BW ha hB hγ hcsp haW hBW
  let ε := min a aW / 10
  have hε : 0 < ε := div_pos (lt_min ha haW) (by norm_num)
  have hεa : 4*ε < a := by
    have := min_le_left a aW
    dsimp [ε] at hε ⊢
    linarith
  have hεW : 4*ε < aW := by
    have := min_le_right a aW
    dsimp [ε] at hε ⊢
    linarith
  obtain ⟨K, hK, hpred⟩ := prediction_budget hB hεa
  obtain ⟨α₀, τ₀, Cexp, hα₀, hτ₀, hCexp, hexp⟩ :=
    hexp d L hd hL trunc M M' p a B γ csp ε ha hB hγ hcsp hε
  let α := min α₀ (ε/16)
  have hα : 0 < α := lt_min hα₀ (by positivity)
  have hαε : 8*α < ε := by
    have := min_le_right α₀ (ε/16)
    dsimp [α]
    linarith
  obtain ⟨Cpath, hCpath, hpath⟩ := GradPathEstimates.proof α ε (5/2)
    hα hαε le_rfl
  obtain ⟨A, hA, hchart⟩ := exists_edgeAverage_le hα
  let τstar := min τ₀ (min (α/16) (1/(2*A)))
  have hτstar : 0 < τstar := lt_min hτ₀ (lt_min (by positivity) (by positivity))
  let J := 2*(Cpath+1)*K^2
  let N := 16*J^3+2*J^2+Cpath*K^2/2
  let F := 64*(Cpath+1)^2*K^2*BW
  let C := (5/4+BW/2)*Cexp + (5/4)*N + F
  have hN : 0 ≤ N := by dsimp [N, J]; positivity
  have hC : 0 < C := by dsimp [C, F]; positivity
  refine ⟨α, τstar, C, hα, hτstar, hC, ?_⟩
  intro τ hτ hτs
  have hτa : 8*τ < α := by
    have hh : τstar ≤ α/16 := (min_le_right ..).trans (min_le_left ..)
    linarith
  have hτA : A*τ ≤ 1/2 := by
    have hh : τstar ≤ 1/(2*A) := (min_le_right ..).trans (min_le_right ..)
    have h := (le_div_iff₀ (by positivity : 0 < 2*A)).mp (hτs.trans hh)
    nlinarith
  obtain ⟨b₀, _, hexp⟩ := hexp α hα (min_le_left ..) hαε
    τ hτ (hτs.trans (min_le_left ..)) hτa
  refine ⟨max b₀ 4, by have := le_max_right b₀ 4; linarith, ?_⟩
  intro g D hgL hDτ htrunc hb V hV E hreg w hw u hu hresp W W' c hW hWb μ v
  have h4 : 4 ≤ D.b := (le_max_right ..).trans hb
  have hb' : 0 ≤ D.b := by linarith
  have hregular := hreg
  obtain ⟨hg, _, _, _, hprecision, _, _, _, hq, _, hframe, hnorm, _, _⟩ := hregular
  have hsmall (x : g.X) : localScale D α V x ≤ 1 :=
    scales_small D V h4 (fun x => hchart g.coarse (d+1) τ hτ.le V hV (g.index x)) hτA x
  have hpath' := (hpath g d τ (D.b^(-(1/2 : ℝ))) hg hτ hτa
    (Real.rpow_nonneg hb' _) V hV w hw hsmall).1
  have hlocal : LocalControl D α ε Cpath V w :=
    ⟨hb', hα, by linarith, hCpath.le, hsmall, hpath'⟩
  let P := g.P D.φ D.incoming.K
  let Cmat := g.C D.φ D.incoming.K
  let T := fun x => ‖dotT D V w x‖^2
  let err := gradError D α V w
  let k := (d-1 : ℝ)*D.b⁻¹
  let pred := g.predict D.φ D.incoming.K V
  let un := fun x => w (g.index x)
  have hP : PredictionControl g P ε K :=
    ⟨hprecision.2.2.2.2.1, hpred g D.φ D.incoming.K hprecision.2.2.2.2.2⟩
  have hwBudget {r : ℝ} (hr : r ≤ aW) (x : g.X) :
      ∑ y, |W x y| * Real.exp (r*siteDist x y) ≤ BW := by
    refine (Finset.sum_le_sum fun y _ => ?_).trans (hWb x)
    rw [mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))) (abs_nonneg _)
  have hmoment := hexp g D hgL hDτ htrunc ((le_max_left ..).trans hb) V hV E hreg w hw u hu hresp
  have hi := integral_le μ W Cmat (D.q V E) v pred un T (fun x => Cexp*err x) k BW
    (fun x y => Real.exp (ε*siteDist (g.index x) (g.index y))) (fun z => (hq z).1)
    (fun x => mul_nonneg hCexp.le (error_nonneg hb' x)) hW.2.2.1
    (fun x => (Finset.sum_le_sum fun y _ => ?_).trans (hwBudget (r := ε)
      (by linarith) x))
    (fun x => ⟨(hmoment x).1, by simpa only [T, k, un, mul_assoc] using (hmoment x).2.1⟩)
    (fun x y => ⟨((hmoment x).2.2 y).1, by
      simpa only [k, un, mul_right_comm Cexp, mul_assoc] using ((hmoment x).2.2 y).2⟩)
  · have hn (x : g.X) : rowMass W x * T x ≤
        rowMass W x * (∑ Y, P x Y * ‖w Y‖^2) + rowMass W x * areaBracket P V w x +
          (5/4)*N*err x := by
      have hh : 0 ≤ rowMass W x := (by norm_num : (0:ℝ) ≤ 3/4).trans (hW.2.2.1 x).1
      have he : 0 ≤ N*err x := mul_nonneg hN (error_nonneg hb' x)
      have hn := mul_le_mul_of_nonneg_left (dotT_le hlocal hP hK E hframe hnorm x) hh
      change rowMass W x * T x ≤
        rowMass W x * ((∑ Y, P x Y * ‖w Y‖^2) + areaBracket P V w x + N*err x) at hn
      linarith [mul_le_mul_of_nonneg_right (hW.2.2.1 x).2 he]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hn x)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hpair := pair_sum hlocal hP (by linarith) hg W W' hW.1 hW.2.2.2.2.1
      (hwBudget hεW.le)
    have hmass := mass_transport P W Cmat W' (by omega) hP.row hW w
    change (∑ x, rowMass W x * ∑ Y, P x Y * ‖w Y‖^2) +
      (∑ x, k*covarianceDensity W Cmat x*‖un x‖^2) ≤ _ at hmass
    simp only [← Finset.mul_sum] at hi
    change (∑ x, ∑ y, W x y * area (un x) (pred y - pred x))/2 ≤
      (g.L : ℝ)^2*pairForm W' V w - (∑ x, rowMass W x * areaBracket P V w x) +
        F * ∑ x, err x at hpair
    rw [← hgL]
    dsimp [C]
    rw [mul_add]
    linarith
  · have hd := CompactMargins.index_dist g hg x y
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hε.le)) (abs_nonneg _)

end GradVelocityMassPair
end
end SigmaModel
