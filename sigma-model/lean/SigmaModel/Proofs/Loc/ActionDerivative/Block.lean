module

public import SigmaModel.Proofs.Loc.ActionDerivative.Mean
public import SigmaModel.Proofs.Loc.ActionDerivative.Mixture
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! `LocBlockDerivative` (L2743, L2754–L2758).
The two positive branches have a bounded exponential ratio, and flatness controls
the derivatives of the selectors in the mixture. -/

public section

namespace SigmaModel

open LocDerivative
open scoped RealInnerProductSpace

private theorem exp_inner_bounds {n : ℕ} {u v : Amb n} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) :
    Real.exp (-b) ≤ Real.exp (b * inner ℝ u v) ∧ Real.exp (b * inner ℝ u v) ≤ Real.exp b := by
  have h := (abs_real_inner_le_norm u v).trans
    (mul_le_mul hu hv (norm_nonneg _) zero_le_one)
  rw [mul_one, abs_le] at h
  exact ⟨Real.exp_monotone (by nlinarith [mul_le_mul_of_nonneg_left h.1 hb]),
    Real.exp_monotone (by simpa using mul_le_mul_of_nonneg_left h.2 hb)⟩

private noncomputable def spinKernel {n : ℕ} (g : StepGrid) (b : ℝ)
    (z : Config (g.block ⊕ Unit) n) : ℝ :=
  let V := Bg.ambientConfig z
  g.blockKernel b (fun k => if hk : k ∈ g.block then V (.inl ⟨k, hk⟩) else 0) (V (.inr ()))

private theorem branch_formula {E : Type*} {n : ℕ} (g : StepGrid) (b : ℝ) (pole : Sph n)
    (s : E → Lattice → Amb n) (v : E → Amb n) (hS : ∀ t k, k ∈ g.block → ‖s t k‖ = 1)
    (hv : ∀ t, ‖v t‖ = 1)
    (e : (E → Amb n) → E → ℝ) (he : ∀ a t, e a t = Real.exp (b * inner ℝ (v t) (a t))) :
    let m := fun t => g.mean (s t)
    let ρ := radius ∘ m
    let F := e (meanDirection ∘ m)
    let G := fun t => ∑ k ∈ g.block, g.weight k * e (fun t => s t k) t
    ∀ t, g.blockKernel b (s t) (v t) = noiseScale b pole * selectorMix ρ F G t := by
  dsimp only
  intro t
  rw [blockKernel_eq_branches g b pole _ (hS t) _ (hv t) Bg.SelectorFlatDeriv.proof.2.2.1]
  simp only [selectorMix, Function.comp_apply, selector_radius, he]
  by_cases h : selector ‖g.mean (s t)‖ = 0
  · simp [h]
  · rw [selector_direction _ h]

private theorem block_mean_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n r : ℕ} {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (s : E → Lattice → Amb n) {x : E} {B : ℝ}
    (hs : ∀ k ∈ g.block, ContDiff ℝ (⊤ : ℕ∞) (fun t => s t k) ∧
      JetBound r (fun t => s t k) x 1 B) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => g.mean (s t)) ∧
      JetBound r (fun t => g.mean (s t)) x 1 B := by
  refine ⟨ContDiff.sum fun k hk => (hs k hk).1.const_smul _, ?_⟩
  have h := JetBound.sum (s := g.block)
    (fun k hk => (hs k hk).2.const_smul (hs k hk).1 (g.weight k))
    (fun k hk => (hs k hk).1.const_smul (g.weight k))
  simpa only [StepGrid.mean, abs_of_nonneg (weight_nonneg hg _), mul_one, weight_sum hg] using h

private structure SpinPath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (r : ℕ) (x : E) (B : ℝ) (v : E → Amb n) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) v
  norm_le t : ‖v t‖ ≤ 1
  jet : JetBound r v x 1 B

private structure RealBranch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (x : E) (b M : ℝ) (f : E → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) f
  jet : JetBound r f x (f x) M
  bound t : Real.exp (-b) ≤ f t ∧ f t ≤ Real.exp b

private noncomputable def expBranch {E : Type*} {n : ℕ} (b : ℝ) (v u : E → Amb n) (t : E) :
    ℝ := Real.exp (b * inner ℝ (v t) (u t))

private theorem expBranch_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n r : ℕ} {x : E} {b B D : ℝ} (hb : 1 ≤ b) (hB : 0 ≤ B) (hD : 0 ≤ D)
    {v u : E → Amb n} (hv : SpinPath r x B v) (hu : SpinPath r x D u) :
    RealBranch r x b ((r.factorial : ℝ) * (B + D) * b) (expBranch b v u) := by
  refine ⟨(contDiff_const.mul (hv.smooth.inner ℝ hu.smooth)).exp, ?_, ?_⟩
  · change JetBound r (fun t => Real.exp (b * inner ℝ (v t) (u t))) x _ _
    simpa only [expBranch, mul_assoc] using
      exp_inner_jet hv.smooth hu.smooth hv.jet hu.jet hb hB hD
  · exact fun t => exp_inner_bounds (hv.norm_le t) (hu.norm_le t) (by linarith)

private theorem sampledBranch_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n r : ℕ} {x : E} {b B M : ℝ} (hb : 1 ≤ b) (hB : 0 ≤ B) {g : StepGrid}
    {A : ℕ → ℝ} (hg : g.IsRegular A) {v : E → Amb n} (hv : SpinPath r x B v)
    (s : E → Lattice → Amb n) (hs : ∀ k ∈ g.block, SpinPath r x B (fun t => s t k))
    (hM : (r.factorial : ℝ) * (B + B) * b ≤ M) :
    RealBranch r x b M (fun t => ∑ k ∈ g.block, g.weight k * expBranch b v (s · k) t) := by
  let e (k : Lattice) := expBranch b v (s · k)
  have h k (hk : k ∈ g.block) := expBranch_bounds hb hB hB hv (hs k hk)
  refine ⟨ContDiff.sum fun k hk => contDiff_const.mul (h k hk).smooth, ?_, ?_⟩
  · have hj k (hk : k ∈ g.block) : JetBound r (e k) x (e k x) M := by
      intro j hj
      refine ((h k hk).jet j hj).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM _) (Real.exp_pos _).le
    have ht := JetBound.sum (s := g.block)
      (fun k hk => (hj k hk).const_smul (h k hk).smooth (g.weight k))
      (fun k hk => (h k hk).smooth.const_smul (g.weight k))
    simpa only [e, smul_eq_mul, abs_of_nonneg (weight_nonneg hg _)] using ht
  · intro t
    constructor
    · calc
        Real.exp (-b) = ∑ k ∈ g.block, g.weight k * Real.exp (-b) := by
          rw [← Finset.sum_mul, weight_sum hg, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
          ((h k hk).bound t).1 (weight_nonneg hg k)
    · calc
        _ ≤ ∑ k ∈ g.block, g.weight k * Real.exp b := Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left ((h k hk).bound t).2 (weight_nonneg hg k)
        _ = _ := by rw [← Finset.sum_mul, weight_sum hg, one_mul]

private theorem smooth_mean_branches (n r : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E)
      (g : StepGrid) (A : ℕ → ℝ) (b : ℝ), g.IsRegular A → 1 ≤ b →
      ∀ (s : E → Lattice → Amb n) (v : E → Amb n),
        (∀ k ∈ g.block, SpinPath r x B (s · k)) → SpinPath r x B v →
        let m (t : E) := g.mean (s t)
        let ρ := radius ∘ m
        let F := expBranch b v (meanDirection ∘ m)
        let G (t : E) := ∑ k ∈ g.block, g.weight k * expBranch b v (s · k) t
        ContDiff ℝ (⊤ : ℕ∞) ρ ∧ RealBranch r x b (M * b) F ∧
          RealBranch r x b (M * b) G ∧
          ∀ j, 1 ≤ j → j ≤ r → ‖iteratedFDeriv ℝ j ρ x‖ ≤ C ^ j := by
  let K₁ : Set (Amb n) := Metric.closedBall 0 1
  have hcompact : IsCompact K₁ := isCompact_closedBall _ _
  obtain ⟨C, hC, hc⟩ := bounded_composition r radius K₁ hcompact (radius_smooth n)
  obtain ⟨D, hD, hd⟩ := bounded_composition r meanDirection K₁ hcompact (meanDirection_smooth n)
  let M := (r.factorial : ℝ) * (B + D * B)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨C * B, M, by positivity, hM, ?_⟩
  intro E _ _ x g A b hg hb s v hS hv
  let m (t : E) := g.mean (s t)
  let u := meanDirection ∘ m
  obtain ⟨hms, hm⟩ := block_mean_jet hg s (fun k hk => ⟨(hS k hk).smooth, (hS k hk).jet⟩)
  have hm₁ : m x ∈ K₁ := by
    simpa [K₁, m, norm_iteratedFDeriv_zero] using hm 0 (Nat.zero_le _)
  have huj : JetBound r u x 1 (D * B) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · simpa [u, norm_iteratedFDeriv_zero] using norm_meanDirection_le (m x)
    · simpa only [one_mul] using hd m x B hms hm₁ hm j hj hj'
  have hu : SpinPath r x (D * B) u :=
    ⟨(meanDirection_smooth n).comp hms, fun t => norm_meanDirection_le (m t), huj⟩
  have hF := expBranch_bounds hb (by positivity) (by positivity) hv hu
  have hG := sampledBranch_bounds hb (by positivity) hg hv s hS (M := M * b) (by
    dsimp [M]
    have h : B ≤ D * B := le_mul_of_one_le_left (by positivity) hD
    gcongr)
  exact ⟨(radius_smooth n).comp hms, hF, hG, fun j hj hjr => hc m x B hms hm₁ hm j hjr hj⟩

private theorem spinKernel_flow {n : ℕ} (g : StepGrid) (b : ℝ)
    (w : LocWord (g.block ⊕ Unit) n) (hw : w.IsUnit) (q : Config (g.block ⊕ Unit) n)
    (t : Times w.length) :
    spinKernel g b (locSpinFlow w t q) = g.blockKernel b
      (fun k => if hk : k ∈ g.block then Bg.rotFlow w t (Bg.ambientConfig q) (.inl ⟨k, hk⟩)
        else 0) (Bg.rotFlow w t (Bg.ambientConfig q) (.inr ())) := by
  unfold spinKernel
  have hdec : Classical.decEq (g.block ⊕ Unit) =
      inferInstanceAs (DecidableEq (g.block ⊕ Unit)) := Subsingleton.elim _ _
  have hflow := (ambient_locSpinFlow w hw t q).trans
    (congrArg (fun d => @Bg.rotFlow (g.block ⊕ Unit) d n w t (Bg.ambientConfig q)) hdec)
  exact congrArg (fun u : (g.block ⊕ Unit) → Amb n =>
    g.blockKernel b (fun k => if hk : k ∈ g.block then u (.inl ⟨k, hk⟩) else 0)
      (u (.inr ()))) hflow

private theorem block_branches (n r : ℕ) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧
      ∀ (g : StepGrid) (A : ℕ → ℝ) (b : ℝ), g.IsRegular A → 1 ≤ b →
      ∀ (w : LocWord (g.block ⊕ Unit) n), w.length = r → w.IsUnit →
      ∀ q : Config (g.block ⊕ Unit) n, ∃ ρ F G : Times w.length → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ρ ∧ RealBranch r 0 b (M * b) F ∧ RealBranch r 0 b (M * b) G ∧
        (∀ j, 1 ≤ j → j ≤ r → ‖iteratedFDeriv ℝ j ρ 0‖ ≤ C ^ j) ∧
        ∀ t, spinKernel g b (locSpinFlow w t q) =
          noiseScale b (q (.inr ())) * selectorMix ρ F G t := by
  classical
  obtain ⟨B, hB, hflow⟩ := flow_jet n r
  obtain ⟨C, M, hC, hM, hbranches⟩ := smooth_mean_branches n r B hB
  refine ⟨C, M, hC, hM, ?_⟩
  intro g A b hg hb w hr hw q
  let s (t : Times w.length) (k : Lattice) :=
    if hk : k ∈ g.block then Bg.rotFlow w t (Bg.ambientConfig q) (.inl ⟨k, hk⟩) else 0
  let v (t : Times w.length) := Bg.rotFlow w t (Bg.ambientConfig q) (.inr ())
  have hSi k (hk : k ∈ g.block) := hflow w hr hw q (.inl ⟨k, hk⟩)
  obtain ⟨hv, hv₁, hvj⟩ := hflow w hr hw q (.inr ())
  have hS k (hk : k ∈ g.block) : SpinPath r 0 B (s · k) := by
    obtain ⟨hs, hn, hj⟩ := hSi k hk
    exact ⟨by simpa [s, hk] using hs, fun t => by simp [s, hk, hn],
      by simpa [s, hk] using hj⟩
  have hsV : SpinPath r 0 B v := ⟨hv, fun t => (hv₁ t).le, hvj⟩
  obtain ⟨hρ, hF, hG, hρj⟩ := hbranches 0 g A b hg hb s v hS hsV
  refine ⟨_, _, _, hρ, hF, hG, hρj, fun t => ?_⟩
  rw [spinKernel_flow g b w hw q t]
  exact branch_formula g b (q (.inr ())) s v
    (fun t k hk => by simpa [s, hk] using (hSi k hk).2.1 t) hv₁
    (expBranch b v) (fun _ _ => rfl) t

private theorem locBlockDerivative_aux : LocBlockDerivative.Stmt := by
  classical
  intro n hn A r hr₁
  obtain ⟨B, D, hB, hD, hbranches⟩ := block_branches n r
  obtain ⟨J, hJ, p, hmix⟩ := selectorMix_jet r hB hD
  obtain ⟨L, hL, hlog⟩ := log_jet_constant r
  refine ⟨p * r, L * J ^ r, by positivity, ?_⟩
  intro g b hg hb w hr hw q
  obtain ⟨ρ, F, G, hρ, ⟨hF, hFj, hFb⟩, ⟨hG, hGj, hGb⟩, hρj, he⟩ :=
    hbranches g A b hg hb w hr hw q
  let f := selectorMix ρ F G
  let a := noiseScale b (q (.inr ()))
  let d t := a * f t
  have ha : 0 < a := noiseScale_pos (by omega : 0 < n) b (q (.inr ()))
  obtain ⟨hf, hp⟩ := selectorMix_smooth_pos hρ hF hG
    (fun t => (Real.exp_pos _).trans_le (hFb t).1)
    (fun t => (Real.exp_pos _).trans_le (hGb t).1)
  have hd : ContDiff ℝ (⊤ : ℕ∞) d := contDiff_const.mul hf
  have hdpos t : 0 < d t := mul_pos ha (hp t)
  have hfj := hmix (0 : Times w.length) hb ρ F G hρ hF hG hρj hFj hGj
    (hFb 0).1 (hFb 0).2 (hGb 0).1 (hGb 0).2
  have hdj : JetBound r d 0 (d 0) (J * b ^ p) := by
    simpa only [d, smul_eq_mul, abs_of_pos ha] using hfj.const_smul hf a
  have hh := hlog d 0 (J * b ^ p) hd hdpos hdj r le_rfl hr₁
  change |locWordDeriv w (fun z => Real.log (spinKernel g b z)) q| ≤ _
  have heq : (fun t => Real.log (spinKernel g b (locSpinFlow w t q))) =
      fun t => Real.log (d t) := funext fun t => congrArg Real.log (he t)
  simp only [locWordDeriv, heq]
  have htest : ‖(fun j : Fin w.length => (Pi.single j (1 : ℝ) : Times w.length))‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => by rw [Pi.norm_single, norm_one]
  let fLog : Times w.length → ℝ := fun t => Real.log (d t)
  have hlen := congrArg (fun j => ‖iteratedFDeriv ℝ j fLog (0 : Times w.length)‖) hr
  exact (ContinuousMultilinearMap.unit_le_opNorm (iteratedFDeriv ℝ w.length fLog 0) htest).trans
    (hlen.le.trans (hh.trans_eq (by rw [mul_pow, pow_mul]; ring)))

/-- The ordered log derivatives of the block kernel are bounded by a power of strength. -/
theorem LocBlockDerivative.proof : LocBlockDerivative.Stmt := locBlockDerivative_aux

end SigmaModel
