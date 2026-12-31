module

public import Phi44Eps.Proofs.S7.Norms.Majorants
import Phi44Eps.Proofs.S7.Coupling.Convolution
import Phi44Eps.Proofs.S7.Coupling.Marginals
import Phi44Eps.Proofs.S7.Loops.Proof
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Scaled.Reindex
import Phi44Eps.Proofs.S7.Scaled.Weights
import Phi44Eps.Proofs.S7.Series.Trees

/-!
# The leading terms and the remainders near a length

Paper `paper/phi44eps.tex`, lines 1858–1872 and 2131–2134. The weights of `Π_R` and `Π_R^B` are sums over the centres of products of the profile. If the profile and its difference quotients have a common
bound with an exponential moment, then so do these sums. Hence the weights of the remainders are Lipschitz in the length in the weighted `ℓ¹` (`MomentLip`). They are invariant under translations, and the
total mass of `E_{4,R}` is zero (line 1870).
-/

@[expose] public section

open Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.NormFlow

/-! ### Products -/

private theorem abs_prod_le {ι : Type} (s : Finset ι) {a B : ι → ℝ} (h : ∀ i, |a i| ≤ B i) : |∏ i ∈ s, a i| ≤ ∏ i ∈ s, B i := by
  rw [abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => h i

private theorem abs_prod_sub_le {ι : Type} [DecidableEq ι] (s : Finset ι) {a b B : ι → ℝ} {t : ℝ} (ht : 0 ≤ t) (ha : ∀ i, |a i| ≤ B i) (hb : ∀ i, |b i| ≤ B i)
    (hab : ∀ i, |a i - b i| ≤ t * B i) : |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ t * (#s * ∏ i ∈ s, B i) := by
  have hB (i : ι) : 0 ≤ B i := (abs_nonneg _).trans (ha i)
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk, prod_insert hk, card_insert_of_notMem hk, Nat.cast_add, Nat.cast_one]
    have h1 : a k * ∏ i ∈ s, a i - b k * ∏ i ∈ s, b i = (a k - b k) * ∏ i ∈ s, a i + b k * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hP : 0 ≤ ∏ i ∈ s, B i := prod_nonneg fun i _ => hB i
    calc _ ≤ t * B k * ∏ i ∈ s, B i + B k * (t * (#s * ∏ i ∈ s, B i)) :=
          add_le_add (mul_le_mul (hab k) (abs_prod_le s ha) (abs_nonneg _) (mul_nonneg ht (hB k))) (mul_le_mul (hb k) ih (abs_nonneg _) (hB k))
      _ = _ := by ring

/-- Sums over `j` of products of functions that are Lipschitz in the length. -/
private theorem LipFamily.trees {X J ι : Type} [Fintype ι] [DecidableEq ι] {R c : ℝ} {ω : X → ℝ} {P : ℝ → Site → ℝ} (hω : ∀ x, 0 ≤ ω x)
    (hP : LipFamily R (fun z => Real.exp (c * siteNorm z)) P) (z : X → J → ι → Site)
    (hsum : ∀ B : Site → ℝ, (Summable fun y => B y * Real.exp (c * siteNorm y)) → Summable fun p : X × J => (∏ i, B (z p.1 p.2 i)) * ω p.1)
    (hfib : ∀ B : Site → ℝ, (Summable fun y => B y * Real.exp (c * siteNorm y)) → ∀ x, Summable fun j => ∏ i, B (z x j i)) :
    LipFamily R ω fun r x => ∑' j, ∏ i, P r (z x j i) := by
  obtain ⟨M, hM, h⟩ := hP
  set B : Site → ℝ := fun y => M y * Real.exp (-(c * siteNorm y)) with hBdef
  have hexp (y : Site) : Real.exp (-(c * siteNorm y)) * Real.exp (c * siteNorm y) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hB : Summable fun y => B y * Real.exp (c * siteNorm y) := hM.congr fun y => by rw [hBdef, mul_assoc, hexp, mul_one]
  have hle {a t : ℝ} {y : Site} (h : a * Real.exp (c * siteNorm y) ≤ t * M y) : a ≤ t * B y := by
    have h1 := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(c * siteNorm y))).le
    rw [mul_assoc, mul_comm (Real.exp _), hexp, mul_one, mul_assoc] at h1
    exact h1
  have hs := hsum B hB
  have hf := hfib B hB
  have hPR : ∀ y, |P R y| ≤ B y := fun y => by simpa using hle (t := 1) (by simpa using (h.self_of_nhds y).1)
  have hB0 (y : Site) : 0 ≤ B y := (abs_nonneg _).trans (hPR y)
  refine ⟨fun x => (1 + Fintype.card ι : ℝ) * ∑' j, (∏ i, B (z x j i)) * ω x, hs.prod.mul_left _, ?_⟩
  filter_upwards [h] with r h x
  have hPr : ∀ y, |P r y| ≤ B y := fun y => by simpa using hle (t := 1) (by simpa using (h y).1)
  have hPd : ∀ y, |P r y - P R y| ≤ |r - R| * B y := fun y => hle (h y).2
  have hT0 : 0 ≤ ∑' j, ∏ i, B (z x j i) := tsum_nonneg fun j => prod_nonneg fun i _ => hB0 _
  have hsummable {Q : Site → ℝ} (hQ : ∀ y, |Q y| ≤ B y) : Summable fun j => ∏ i, Q (z x j i) :=
    Summable.of_norm_bounded (hf x) fun j => abs_prod_le univ fun i => hQ _
  rw [tsum_mul_right]
  constructor
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hω x)
    refine (tsum_of_norm_bounded (hf x).hasSum fun j => (Real.norm_eq_abs _).le.trans (abs_prod_le univ fun i => hPr _)).trans ?_
    exact le_mul_of_one_le_left hT0 (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hω x)
    rw [← (hsummable hPr).tsum_sub (hsummable hPR)]
    refine (tsum_of_norm_bounded (((hf x).hasSum.mul_left (Fintype.card ι : ℝ)).mul_left |r - R|) fun j =>
      (Real.norm_eq_abs _).le.trans (abs_prod_sub_le univ (abs_nonneg _) (fun i => hPr (z x j i)) (fun i => hPR (z x j i)) fun i => hPd (z x j i))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hT0) (abs_nonneg _)

/-! ### The leading terms -/

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

private theorem fiber {X J : Type} {F : X → J → ℝ} {ω : X → ℝ} (hω : ∀ x, 0 < ω x) (h : Summable fun p : X × J => F p.1 p.2 * ω p.1) (x : X) :
    Summable (F x) :=
  ((h.prod_factor x).mul_right (ω x)⁻¹).congr fun _ => mul_inv_cancel_right₀ (hω x).ne' _

theorem quarticTree_momentLip (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    MomentLip R fun r => (quarticTree ε g lam r : (Fin 4 → Site) → ℝ) := by
  obtain ⟨c, hc, h⟩ := profile_lipFamily hp hR hχ
  have hs (B : Site → ℝ) (hB : Summable fun y => B y * Real.exp (c * siteNorm y)) :
      Summable fun p : PinnedFamily Site 4 × Site => (∏ i, B (p.1.1 i - p.2)) * expSize (c / 2) p.1 :=
    FlowSeries.summable_star (by norm_num) hc.le fun _ => hB
  have hf (B : Site → ℝ) (hB : Summable fun y => B y * Real.exp (c * siteNorm y)) (x : PinnedFamily Site 4) : Summable fun w : Site => ∏ i, B (x.1 i - w) :=
    fiber (F := fun (x : PinnedFamily Site 4) w => ∏ i, B (x.1 i - w)) (ω := expSize (c / 2)) (fun x => Real.exp_pos _) (hs B hB) x
  have h1 : LipFamily R (expSize (c / 2)) fun r (x : PinnedFamily Site 4) => ∑' w : Site, ∏ i, profileWeight ε g lam r (x.1 i - w) :=
    LipFamily.trees (fun x => (Real.exp_pos _).le) h (fun (x : PinnedFamily Site 4) (w : Site) i => x.1 i - w) hs hf
  exact h1.weight (C := 1 + (c / 2)⁻¹) (by positivity) (size_le_expSize (half_pos hc))

private def pairArgs (B : Finset (Fin 6)) (x : PinnedFamily Site 6) (w : Site × Site) : Option (Fin 6) → Site
  | none => w.2 - w.1
  | some i => x.1 i - if i ∈ B then w.1 else w.2

theorem sexticTree_momentLip (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (B : Finset (Fin 6)) :
    MomentLip R fun r => sexticTree ε g lam r B := by
  obtain ⟨c, hc, h⟩ := profile_lipFamily hp hR hχ
  have hs (b : Site → ℝ) (hb : Summable fun y => b y * Real.exp (c * siteNorm y)) :
      Summable fun p : PinnedFamily Site 6 × (Site × Site) => (∏ i, b (pairArgs B p.1 p.2 i)) * expSize (c / 2) p.1 := by
    simp only [Fintype.prod_option, pairArgs]
    exact FlowSeries.summable_pair (by norm_num) hc.le B hb fun _ => hb
  have hf (b : Site → ℝ) (hb : Summable fun y => b y * Real.exp (c * siteNorm y)) (x : PinnedFamily Site 6) :
      Summable fun w : Site × Site => ∏ i, b (pairArgs B x w i) :=
    fiber (F := fun (x : PinnedFamily Site 6) w => ∏ i, b (pairArgs B x w i)) (ω := expSize (c / 2)) (fun x => Real.exp_pos _) (hs b hb) x
  have h1 : LipFamily R (expSize (c / 2)) fun r (x : PinnedFamily Site 6) => ∑' w : Site × Site, ∏ i, profileWeight ε g lam r (pairArgs B x w i) :=
    LipFamily.trees (fun x => (Real.exp_pos _).le) h (pairArgs B) hs hf
  simp only [Fintype.prod_option, pairArgs] at h1
  exact h1.weight (C := 1 + (c / 2)⁻¹) (by positivity) (size_le_expSize (half_pos hc))

/-! ### The remainders -/

theorem quarticRemainder_momentLip (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    MomentLip R fun r => (quarticRemainder ε g lam r : (Fin 4 → Site) → ℝ) := by
  have hg := (runningEquations ε g lam R hp hR hχ).2.2.2.2.2.2.differentiableAt
  have hω (x : PinnedFamily Site 4) : 0 ≤ size x.1 := (size_pos x.1).le
  have h1 : MomentLip R fun r => (shapeWeight ε g lam r : (Fin 4 → Site) → ℝ) := shapeWeight_momentLip hp hR hχ (n := 2) (by norm_num)
  have h2 := LipFamily.add h1 (LipFamily.smul (quarticTree_momentLip hp hR hχ) hω (hg.const_mul (-6))) hω
  refine (congrArg (LipFamily R _) (funext fun r => funext fun x => ?_)).mp h2
  simp only [quarticRemainder]
  ring

theorem sexticRemainder_momentLip (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    MomentLip R (sexticRemainder ε g lam) := by
  obtain ⟨hs, _, _, _, hC, _, hg⟩ := runningEquations ε g lam R hp hR hχ
  have hω (x : PinnedFamily Site 6) : 0 ≤ size x.1 := (size_pos x.1).le
  have h1 : MomentLip R fun r => (shapeWeight ε g lam r : (Fin 6 → Site) → ℝ) := shapeWeight_momentLip hp hR hχ (n := 3) (by norm_num)
  have hφ : DifferentiableAt ℝ (fun r => -36 * scaledChi ε g lam r * runningCoupling ε g lam r ^ 2) R := by
    have hS : DifferentiableAt ℝ (scaledChi ε g lam) R := (Scaled.hasDerivAt_rpow (-alphaExp ε) hR).differentiableAt.mul hC.differentiableAt
    exact (hS.const_mul (-36)).mul (hg.differentiableAt.pow 2)
  have h2 := LipFamily.add h1 (LipFamily.smul (LipFamily.sum tripleSplits hω fun B _ => sexticTree_momentLip hp hR hχ B) hω hφ) hω
  refine (congrArg (LipFamily R _) (funext fun r => funext fun x => ?_)).mp h2
  simp only [sexticRemainder]
  ring

/-! ### Translations -/

private theorem shapeWeight_invariant (hp : IsFlowParam ε g lam) (hR : 0 < R) (m : ℕ) : Invariant fun x : Fin m → Site => shapeWeight ε g lam R x := fun x c => by
  simp only [shapeWeight, Scaled.cumulant_translate hp hR]

private theorem quarticTree_invariant (m : ℕ) : Invariant fun x : Fin m → Site => quarticTree ε g lam R x := fun x c => by
  simp only [quarticTree, starShape]
  rw [← (Equiv.addRight c).tsum_eq]
  refine tsum_congr fun w => prod_congr rfl fun i _ => ?_
  rw [Equiv.coe_addRight, add_sub_add_right_eq_sub]

private theorem sexticTree_invariant (m : ℕ) (B : Finset (Fin m)) : Invariant fun x : Fin m → Site => sexticTree ε g lam R B x := fun x c => by
  simp only [sexticTree, pairShape]
  rw [← ((Equiv.addRight c).prodCongr (Equiv.addRight c)).tsum_eq]
  refine tsum_congr fun w => ?_
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.coe_addRight, add_sub_add_right_eq_sub]
  refine congrArg _ (prod_congr rfl fun i _ => ?_)
  split_ifs <;> rw [add_sub_add_right_eq_sub]

theorem quarticRemainder_invariant (hp : IsFlowParam ε g lam) (hR : 0 < R) : Invariant fun x : Fin 4 → Site => quarticRemainder ε g lam R x := fun x c => by
  have h1 := shapeWeight_invariant hp hR 4 x c
  have h2 := quarticTree_invariant (ε := ε) (g := g) (lam := lam) (R := R) 4 x c
  simp only [quarticRemainder] at h1 h2 ⊢
  rw [h1, h2]

theorem sexticRemainder_invariant (hp : IsFlowParam ε g lam) (hR : 0 < R) : Invariant (sexticRemainder ε g lam R) := fun x c => by
  have h1 := shapeWeight_invariant hp hR 6 x c
  have h2 (B : Finset (Fin 6)) := sexticTree_invariant (ε := ε) (g := g) (lam := lam) (R := R) 6 B x c
  simp only [sexticRemainder] at h1 h2 ⊢
  simp only [h1, h2]

/-! ### The total mass -/

/-- The total mass of `E_{4,R}` is zero (line 1870). -/
theorem shapeMass_quarticRemainder (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    shapeMass (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ) = 0 := by
  obtain ⟨hs, -, -, -, h6⟩ := loopMasses ε g lam R hp hR hχ
  have h1 : MomentLip R fun r => (shapeWeight ε g lam r : (Fin 4 → Site) → ℝ) := shapeWeight_momentLip hp hR hχ (n := 2) (by norm_num)
  have hT : HasSum (fun x : PinnedFamily Site 4 => quarticTree ε g lam R x.1) 1 := by
    have h := Coupling.quartic_contact (k := fun _ => 1) (A := 1) hs (Coupling.profileWeight_neg hp hR) fun _ => by simp
    have h2 := (Coupling.hasSum_mul_pair hs.profile.2 hs.profile.2).tsum_eq
    simp only [mul_one, h2] at h
    refine h.congr_fun fun x => ?_
    rw [Coupling.contactWeight, one_mul]
  have h := (h1.hasMoment.self_of_nhds.summable.hasSum.sub (hT.mul_left (6 * runningCoupling ε g lam R))).tsum_eq
  rw [shapeMass]
  refine h.trans ?_
  change shapeMass (shapeWeight ε g lam R : (Fin 4 → Site) → ℝ) - _ = 0
  rw [h6, mul_one, sub_self]

end Phi44Eps.Proofs.NormFlow
