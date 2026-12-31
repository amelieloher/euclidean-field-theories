module

public import SigmaModel.Proofs.Loc.Near.KineticControl
import Mathlib.Tactic.Ring

/-! Passage from the kinetic density formula to its frozen and restored rotation jets
in `LocDerivativeNear` (L3002 and L3008). -/

public section

namespace SigmaModel.LocNear

variable {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ} (T : Periods G)

open Classical in
@[expose] noncomputable def kineticPart (K : StepGeometry) (i : ℕ) (u : ℝ) (restore : Bool)
    (base q : Config G n) : ℝ :=
  ∑ e : EdgeOf G, (
    (if restore || decide (‖T.diff base e‖ ≤ u)
      then K.c₀ * ‖T.diff q e‖ ^ 2 / 2 else K.dStar * u * ‖T.diff q e‖) +
    (if restore then 1 else T.mask K.rStar u base e) *
      (‖K.apply i (bondDiff (T.extend q)) (T.liftBond e)‖ ^ 2 / 2))

open Classical in
noncomputable def chordWeight (K : StepGeometry) (u : ℝ) (restore : Bool)
    (base : Config G n) (e : EdgeOf G) : ℝ :=
  if restore || decide (‖T.diff base e‖ ≤ u) then K.c₀ / 2 else 0

noncomputable def rootWeight (K : StepGeometry) (u : ℝ) (restore : Bool)
    (base : Config G n) (e : EdgeOf G) : ℝ :=
  (if restore then 1 else T.mask K.rStar u base e) / 2

open Classical in
noncomputable def longChordTerm (K : StepGeometry) (u : ℝ) (restore : Bool)
    (base q : Config G n) : ℝ :=
  ∑ e : EdgeOf G, if restore || decide (‖T.diff base e‖ ≤ u) then 0
    else K.dStar * u * ‖T.diff q e‖

theorem kinetic_restrict {L : ℕ} [NeZero L] {φ : ℝ → ℝ} {C : ℝ} {K : StepGeometry}
    (hv : K.IsValid φ L C) (i : ℕ) (u : ℝ) (restore : Bool)
    (base q p : Config G n) (S : Finset G)
    (hshort : ∀ e : EdgeOf G, e.1 ∈ S ∨ T.tip e ∈ S → ‖T.diff base e‖ ≤ u)
    (hp : ∀ x ∉ S, p x = q x) :
    kineticPart T K i u restore base p =
      kineticQuadratic T (chordWeight T K u restore base) (rootWeight T K u restore base)
        K i S q (Bg.ambientConfig p) + longChordTerm T K u restore base q := by
  classical
  unfold kineticPart kineticQuadratic longChordTerm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [restrictedQuadratic_eq S q p _ hp, restrictedQuadratic_eq S q p _ hp,
    rootMap_apply T hv]
  change _ = chordWeight T K u restore base e * ‖T.diff p e‖ ^ 2 + _ + _
  unfold chordWeight rootWeight
  by_cases he : ‖T.diff base e‖ ≤ u
  · cases restore <;> simp [he] <;> ring
  · have h₁ : e.1 ∉ S := fun h => he (hshort e (Or.inl h))
    have h₂ : T.tip e ∉ S := fun h => he (hshort e (Or.inr h))
    have heq : T.diff p e = T.diff q e := by simp [Periods.diff, hp _ h₁, hp _ h₂]
    cases restore <;> simp [he, heq] <;> ring

open Classical in
theorem kinetic_pullback {L : ℕ} [NeZero L] {φ : ℝ → ℝ} {C : ℝ} {K : StepGeometry}
    (hv : K.IsValid φ L C) (i : ℕ) (u : ℝ) (restore : Bool)
    (base q : Config G n) (word : LocWord G n) (hw : word.IsUnit) (S : Finset G)
    (hS : ∀ c ∈ word, c.1 ∈ S)
    (hshort : ∀ e : EdgeOf G, e.1 ∈ S ∨ T.tip e ∈ S → ‖T.diff base e‖ ≤ u) :
    let f := kineticQuadratic T (chordWeight T K u restore base)
      (rootWeight T K u restore base) K i S q
    ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ t,
      kineticPart T K i u restore base (locSpinFlow word t q) =
        f (Bg.ambientConfig (locSpinFlow word t q)) + longChordTerm T K u restore base q := by
  intro f
  refine ⟨kineticQuadratic_smooth T _ _ _ _ _ _, fun t => ?_⟩
  refine kinetic_restrict T hv i u restore base q _ S hshort (fun x hx => ?_)
  apply (spin_motion word hw t q ‖t‖ (norm_nonneg _)
    (fun j => (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ j)) x).2
  rintro h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
  exact hx (hS c hc)

private theorem kinetic_word_eq {L : ℕ} [NeZero L] {φ : ℝ → ℝ} {C : ℝ}
    {K : StepGeometry} (hv : K.IsValid φ L C) (i : ℕ) (u : ℝ) (restore : Bool)
    (base q : Config G n) (word : LocWord G n) (hw : word.IsUnit) (hl : 1 ≤ word.length)
    (S : Finset G) (hS : ∀ c ∈ word, c.1 ∈ S)
    (hshort : ∀ e : EdgeOf G, e.1 ∈ S ∨ T.tip e ∈ S → ‖T.diff base e‖ ≤ u) :
    locWordDeriv word (kineticPart T K i u restore base) q =
      locWordDeriv word (fun p => kineticQuadratic T (chordWeight T K u restore base)
        (rootWeight T K u restore base) K i S q (Bg.ambientConfig p)) q := by
  obtain ⟨hf, he⟩ := kinetic_pullback T hv i u restore base q word hw S hS hshort
  let f := kineticQuadratic T (chordWeight T K u restore base)
    (rootWeight T K u restore base) K i S q
  have hF : ContDiff ℝ word.length (fun t => f (Bg.ambientConfig (locSpinFlow word t q))) := by
    simp only [spin_flow_ambient word hw]
    exact (hf.of_le (by simp)).comp ((smooth_ambient_flow word word.length).comp
      (contDiff_id.prodMk contDiff_const))
  simp only [locWordDeriv, he]
  rw [show (fun t => f (Bg.ambientConfig (locSpinFlow word t q)) +
    longChordTerm T K u restore base q) =
    (fun t => f (Bg.ambientConfig (locSpinFlow word t q))) +
      (fun _ => longChordTerm T K u restore base q) from rfl]
  rw [iteratedFDeriv_add_apply hF.contDiffAt contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega : word.length ≠ 0)]
  simp only [Pi.zero_apply, add_zero, f]

open Classical in
theorem kinetic_bounds (k : ℕ) (hk : 1 ≤ k) {L : ℕ} [NeZero L] {φ : ℝ → ℝ} {C : ℝ}
    {K : StepGeometry} (hv : K.IsValid φ L C) (hK : K.c₀ ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ}
      (T : Periods G) (i : ℕ) (u d : ℝ) (S : Finset G) (base q : Config G n)
      (word : LocWord G n) (_hw : word.IsUnit) (_hword : word.length = k)
      (_hS : ∀ c ∈ word, c.1 ∈ S) (_hS' : S.card ≤ k)
      (_hshort : ∀ e : EdgeOf G, e.1 ∈ S ∨ T.tip e ∈ S → ‖T.diff base e‖ ≤ u)
      (_hmask : ∀ e : EdgeOf G, T.mask K.rStar u base e ≠ 1 →
        ∀ x ∈ S, d ≤ (T.graphDist e.1 x : ℝ)),
      |locWordDeriv word (kineticPart T K i u false base) q| ≤ B ∧
      |locWordDeriv word (kineticPart T K i u true base) q -
        locWordDeriv word (kineticPart T K i u false base) q| ≤ B * Real.exp (-d / K.rStar) := by
  obtain ⟨B, hB, hbound⟩ := kinetic_word_jet k hk
  obtain ⟨D, hD, hsum⟩ := root_restriction_budget hv
  have hC : 0 ≤ C := by simpa using hv.bound 0 0 ∅
  have hc₀ : 0 ≤ K.c₀ := by linarith [hv.pos.1, hv.pos.2.1]
  refine ⟨B * (1 + 8 * k + C * D * k), by positivity, ?_⟩
  intro G _ _ n T i u d S base q word hw hword hS hS' hshort hmask
  have hwlen : 1 ≤ word.length := by rwa [hword]
  let α := chordWeight T K u false base
  let γ := rootWeight T K u false base
  let E := fun p : Config G n => kineticQuadratic T α γ K i S q (Bg.ambientConfig p)
  let f := kineticQuadratic (n := n) T α γ K i S q
  let α' := fun e => chordWeight T K u true base e - α e
  let γ' := fun e => rootWeight T K u true base e - γ e
  let E' := fun p : Config G n => kineticQuadratic T α' γ' K i S q (Bg.ambientConfig p)
  let g := kineticQuadratic (n := n) T α' γ' K i S q
  have hα (e) : |α e| ≤ 1 := by
    dsimp [α, chordWeight]
    split <;> simp [abs_of_nonneg (show 0 ≤ K.c₀ / 2 by positivity)]; linarith
  have hγ (e) : |γ e| ≤ 1 := by
    simp only [γ, rootWeight, Bool.false_eq_true, ite_false, Periods.mask]
    split <;> norm_num
  have hγ' (e) : |γ' e| ≤ 1 := by
    change |(1 : ℝ) / 2 - T.mask K.rStar u base e / 2| ≤ 1
    unfold Periods.mask
    split <;> norm_num
  have ha' (e : EdgeOf G) : |α' e| * ‖(chordMap (n := n) T e).comp (supportMap S)‖ = 0 := by
    by_cases he : ‖T.diff base e‖ ≤ u
    · simp [α', α, chordWeight, he]
    · rw [chord_restriction_zero T S e ⟨fun h => he (hshort e (Or.inl h)),
        fun h => he (hshort e (Or.inr h))⟩, norm_zero, mul_zero]
  have hchord : (∑ e, |α e| * ‖(chordMap (n := n) T e).comp (supportMap S)‖) ≤ 8 * S.card :=
    (Finset.sum_le_sum (fun e _ => mul_le_of_le_one_left (norm_nonneg _) (hα e))).trans
      (chord_restriction_sum (n := n) T S)
  have hroot : (∑ e, |γ e| * ‖(rootMap (n := n) T K i e).comp (supportMap S)‖) ≤ D * S.card :=
    (Finset.sum_le_sum (fun e _ => mul_le_of_le_one_left (norm_nonneg _) (hγ e))).trans
      (by simpa using hsum (n := n) T i S Finset.univ 0 (fun _ _ _ _ => Nat.cast_nonneg _))
  let A := Finset.univ.filter fun e => T.mask K.rStar u base e ≠ 1
  have hroot' : (∑ e, |γ' e| * ‖(rootMap (n := n) T K i e).comp (supportMap S)‖) ≤
      D * S.card * Real.exp (-d / K.rStar) := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · exact (Finset.sum_le_sum (fun e _ => mul_le_of_le_one_left (norm_nonneg _) (hγ' e))).trans
        (hsum T i S A d (fun e he => hmask e ((Finset.mem_filter.mp he).2)))
    · intro e _ he
      have he' : T.mask K.rStar u base e = 1 := by by_contra h; exact he (by simp [A, h])
      simp [γ', γ, rootWeight, he']
  rw [kinetic_word_eq T hv i u false base q word hw hwlen S hS hshort,
    kinetic_word_eq T hv i u true base q word hw hwlen S hS hshort]
  change |locWordDeriv word E q| ≤ _ ∧
    |locWordDeriv word _ q - locWordDeriv word E q| ≤ _
  have hlin : locWordDeriv word (fun p => kineticQuadratic T (chordWeight T K u true base)
      (rootWeight T K u true base) K i S q (Bg.ambientConfig p)) q -
      locWordDeriv word E q = locWordDeriv word E' q := by
    have he (t : Fin word.length → ℝ) :
        kineticQuadratic T (chordWeight T K u true base) (rootWeight T K u true base)
          K i S q (Bg.ambientConfig (locSpinFlow word t q)) =
          E' (locSpinFlow word t q) + E (locSpinFlow word t q) := by
      dsimp [E', E, α', γ', kineticQuadratic]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    have hf (a a' : EdgeOf G → ℝ) : ContDiffAt ℝ word.length (fun t =>
        kineticQuadratic T a a' K i S q (Bg.ambientConfig (locSpinFlow word t q))) 0 := by
      simp only [spin_flow_ambient word hw]
      exact (((kineticQuadratic_smooth T a a' K i S q).of_le (by simp)).comp
        ((smooth_ambient_flow word word.length).comp
          (contDiff_id.prodMk contDiff_const))).contDiffAt
    unfold locWordDeriv
    simp only [he]
    rw [show (fun t => E' (locSpinFlow word t q) + E (locSpinFlow word t q)) =
      (fun t => E' (locSpinFlow word t q)) + (fun t => E (locSpinFlow word t q)) from rfl,
      iteratedFDeriv_add_apply (hf α' γ') (hf α γ)]
    simp [E, E']
  rw [hlin]
  have hSr : (S.card : ℝ) ≤ k := by exact_mod_cast hS'
  have h₁ := hbound T hv α γ i q word hw hword S hS
  have h₂ := hbound T hv α' γ' i q word hw hword S hS
  simp only [ha', Finset.sum_const_zero, zero_add] at h₂
  constructor
  · exact h₁.trans (by
      have hz := add_le_add hchord (mul_le_mul_of_nonneg_left hroot hC)
      apply mul_le_mul_of_nonneg_left _ hB.le
      nlinarith [mul_le_mul_of_nonneg_right hSr (show 0 ≤ 8 + C * D by positivity)])
  · exact h₂.trans (by
      calc
        _ ≤ B * (C * (D * S.card * Real.exp (-d / K.rStar))) := by gcongr
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_right hSr (show 0 ≤ C * D by positivity)
          have h' : C * (D * S.card) ≤ 1 + 8 * k + C * D * k := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right h' (show
            0 ≤ B * Real.exp (-d / K.rStar) by positivity)])

end SigmaModel.LocNear
