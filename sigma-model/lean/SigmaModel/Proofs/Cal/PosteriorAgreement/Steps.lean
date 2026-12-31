module

public import SigmaModel.Statements.Cal.Posterior
public import SigmaModel.Statements.Cal.Support
public import SigmaModel.Proofs.Cal.PosteriorAgreement.Geometry
public import SigmaModel.Proofs.Cal.PosteriorAgreement.Completion
public import SigmaModel.Proofs.Cal.PosteriorAgreement.Decay

/-!
# One reverse step of the iteration
For `CalPosteriorAgreement`, P2:L4701–4706: the one-step bound of `CalPosteriorStep` read on
windows of the starting grid, its decay with the depth, and the measurable completion of a mean.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.CalPosteriorAgreement

open Compact Stiff Cal

variable {r : Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true}

/-- The agreement clause of `CalPosteriorStep` for one reference experiment. -/
@[expose] def StepAgreement (r : Rules) (E : Reference D true) (C c : ℝ) (P : ℕ) : Prop :=
  ∀ u : ReverseStep s, letI := s.levelNeZero hs true u.source
    ∀ (A : Finset (s.LevelSite true u.source)), A.Nonempty →
    ∀ f : Level s true u.target → ℝ, Measurable f → (∀ q, |f q| ≤ 1) →
      (∀ q q', Set.EqOn q q' (descendants s hs true u.target u.source A) → f q = f q') →
    ∀ V V', V ∈ u.support D r true → V' ∈ u.support D r true →
      ∀ radius : ℕ, Set.EqOn V V' (Compact.neighbourhood A radius) →
        |(∫ q, f q ∂u.kernel E V) - ∫ q, f q ∂u.kernel E V'| ≤
          C * (D.b u.source.val)^P * (1+(A.card : ℝ))^P * Real.exp (-c*radius)

theorem isMarkov_step (hM : E.Markov) (u : ReverseStep s) : IsMarkovKernel (u.kernel E) := by
  obtain ⟨-, hinit, -, hsteps, happ, -⟩ := hM
  match u with
  | .inl none => exact hinit
  | .inl (some k) => exact hsteps k
  | .inr k => exact happ k

theorem isClosed_support (u : ReverseStep s) : IsClosed (u.support D r true) := by
  match u with
  | .inl none => exact isClosed_closure
  | .inl (some _) => exact isClosed_closure
  | .inr _ => exact isClosed_closure

/-- The one-step bound at depth `m` below the starting level, as a geometric term. -/
@[expose] def StepDecay (r : Rules) (E : Reference D true) (i : Fin (s.J+1))
    (A : Finset (s.LevelSite true i)) (t : ℕ) (Q q : ℝ) : Prop :=
  ∀ u : ReverseStep s, u.source ≤ i →
    ∀ G : Level s true u.target → ℝ, Measurable G → (∀ x, |G x| ≤ 1) →
    ∀ w w' : ℕ, (∀ x x', Set.EqOn x x' (window hs i u.target A w) → G x = G x') →
      window hs i u.target A w ⊆
        descendants s hs true u.target u.source (window hs i u.source A w') →
      w' ≤ 2*t*((i.val-u.source.val)+1)+4 →
    ∀ V V', V ∈ u.support D r true → V' ∈ u.support D r true →
    ∀ ρ : ℕ, t*((i.val-u.source.val)+1) ≤ ρ →
      Set.EqOn V V' (window hs i u.source A (w'+ρ)) →
      |(∫ x, G x ∂u.kernel E V) - ∫ x, G x ∂u.kernel E V'| ≤
        Q * q^((i.val-u.source.val)+1)

/-- The strength grows at most linearly with the depth. -/
theorem strength_le (hr : r.Valid) (hC : r.ChainInput D) (hH : 1 ≤ s.H)
    {k i : Fin (s.J+1)} (hki : k ≤ i) :
    1 ≤ D.b i.val ∧ 0 ≤ D.b k.val ∧
      D.b k.val ≤ r.CL*(r.CL+1) * D.b i.val * (1+((i.val-k.val : ℕ) : ℝ)) := by
  have hCL : 0 < r.CL := by
    unfold Rules.Valid at hr
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hCL, -⟩ := hr
    exact hCL
  have clock := hC.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, hlow, -, hlin, -⟩ := clock
  have hiJ : i.val ≤ s.J := Nat.lt_succ_iff.mp i.isLt
  have hki' : k.val ≤ i.val := hki
  have hkJ : k.val ≤ s.J := hki'.trans hiJ
  have hbi : 1 ≤ D.b i.val := hH.trans (hlow _ hiJ)
  refine ⟨hbi, (zero_le_one.trans hH).trans (hlow _ hkJ), ?_⟩
  have hi := (hlin _ hiJ).2.1
  have hk := (hlin _ hkJ).2.2
  rw [div_le_iff₀ hCL] at hi
  have hsub : ((s.J-k.val : ℕ) : ℝ) = ((s.J-i.val : ℕ) : ℝ) + ((i.val-k.val : ℕ) : ℝ) := by
    rw [← Nat.cast_add]; congr 1; omega
  have hm : (0 : ℝ) ≤ ((i.val-k.val : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : s.H + ((s.J-k.val : ℕ) : ℝ) ≤ (r.CL+1) * D.b i.val * (1+((i.val-k.val : ℕ) : ℝ)) := by
    have hb : 0 ≤ D.b i.val := zero_le_one.trans hbi
    nlinarith [mul_nonneg (mul_nonneg hCL.le hb) hm, mul_le_mul_of_nonneg_right hbi hm]
  calc D.b k.val ≤ r.CL*(s.H + ((s.J-k.val : ℕ) : ℝ)) := hk
    _ ≤ r.CL*((r.CL+1) * D.b i.val * (1+((i.val-k.val : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 hCL.le
    _ = _ := by ring

/-- The one-step bound with the constants of `exists_decay` is a geometric term. -/
theorem stepDecay_of (hr : r.Valid) (hC : r.ChainInput D) (hH : 1 ≤ s.H)
    {C c K : ℝ} {P t : ℕ} (hstep : StepAgreement r E C c P)
    (hdecay : ∀ (m w ρ B : ℕ) (β b a : ℝ), 0 ≤ β → 1 ≤ b → 0 ≤ a →
      β ≤ r.CL*(r.CL+1)*b*(1+m) →
      (B : ℝ) ≤ a * ((r.L : ℝ)^m)^2 * (2*w+1)^2 → w ≤ 2*t*(m+1)+4 → t*(m+1) ≤ ρ →
      C * β^P * (1+(B : ℝ))^P * Real.exp (-c*ρ) ≤
        K * b^P * (1+a)^P * Real.exp (-c*t/4)^(m+1))
    {i : Fin (s.J+1)} {A : Finset (s.LevelSite true i)} (hA : A.Nonempty) :
    StepDecay r E i A t (K * (D.b i.val)^P * (1+(A.card : ℝ))^P) (Real.exp (-c*t/4)) := by
  intro u hu G hG hG1 w w' hloc hsub hw' V V' hV hV' ρ hρ heq
  have := s.levelNeZero hs true u.source
  obtain ⟨hbi, hb0, hb⟩ := strength_le hr hC hH hu
  set B := window hs i u.source A w' with hB
  have h := hstep u B (window_nonempty hs hu hA w') G hG hG1
    (fun x x' hx => hloc x x' (hx.mono (Finset.coe_subset.mpr hsub))) V V' hV hV' ρ
    (heq.mono (Finset.coe_subset.mpr (neighbourhood_window_subset hs i u.source A w' ρ)))
  refine h.trans ?_
  have hL : s.L = r.L := hC.2.1
  have hcard : (B.card : ℝ) ≤
      (A.card : ℝ) * ((r.L : ℝ)^(i.val-u.source.val))^2 * (2*w'+1)^2 := by
    have := card_window_le hs hu A w'
    rw [hL] at this
    exact_mod_cast this
  exact hdecay _ w' ρ B.card _ _ (A.card : ℝ) hb0 hbi (Nat.cast_nonneg _) hb hcard hw' hρ

/-- A mean under one reverse step has a measurable version on a window, within its oscillation. -/
theorem exists_completion (hM : E.Markov) {i : Fin (s.J+1)} {A : Finset (s.LevelSite true i)}
    {t : ℕ} {Q q : ℝ} (hQ : StepDecay r E i A t Q q)
    (u : ReverseStep s) (hu : u.source ≤ i) (G : Level s true u.target → ℝ)
    (hG : Measurable G) (hG1 : ∀ x, |G x| ≤ 1) (w w' : ℕ)
    (hloc : ∀ x x', Set.EqOn x x' (window hs i u.target A w) → G x = G x')
    (hsub : window hs i u.target A w ⊆
      descendants s hs true u.target u.source (window hs i u.source A w'))
    (hw' : w' ≤ 2*t*((i.val-u.source.val)+1)+4) (ρ : ℕ)
    (hρ : t*((i.val-u.source.val)+1) ≤ ρ) :
    ∃ G' : Level s true u.source → ℝ, Measurable G' ∧ (∀ x, |G' x| ≤ 1) ∧
      (∀ x x', Set.EqOn x x' (window hs i u.source A (w'+ρ)) → G' x = G' x') ∧
      ∀ V ∈ u.support D r true,
        |(∫ x, G x ∂u.kernel E V) - G' V| ≤ Q * q^((i.val-u.source.val)+1) := by
  have := s.levelNeZero hs true u.source
  have := isMarkov_step hM u
  have hmeas : Measurable fun V => ∫ x, G x ∂u.kernel E V :=
    (hG.stronglyMeasurable.integral_kernel (κ := u.kernel E)).measurable
  have hbd : ∀ V, |∫ x, G x ∂u.kernel E V| ≤ 1 := fun V => by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun x => ?_)).trans_eq
      (by simp)
    exact hG1 x
  exact exists_measurable_local_approx (isClosed_support (r := r) (D := D) u)
    (window hs i u.source A (w'+ρ)) _ hmeas zero_le_one hbd fun V hV V' hV' heq =>
      hQ u hu G hG hG1 w w' hloc hsub hw' V V' hV hV' ρ hρ heq

end SigmaModel.CalPosteriorAgreement
