module

public import SigmaModel.Proofs.Cal.CancelRecursion.Geometry
public import SigmaModel.Statements.Bg.Sphere.Harmonics
public import SigmaModel.Defs.Dynamics
import SigmaModel.Proofs.Point.Positive.Correlation
import SigmaModel.Proofs.Spin.Contraction.Alignment

/-!
# Test families of `CalCancelRecursion`
The properties of the family `F` which pass through one step of the recursion of P2:L4889, and
the two families averaged by it: the retracted first test and the cutoff of the remainder
(P2:L4891, P2:L4902).
-/

public section

open MeasureTheory Set

namespace SigmaModel.CalCancelRecursion

open Compact Bg

variable {R n l : ℕ}

/-! ### Harmonics and rotations -/

theorem harmonic_mem (l : ℕ) (v : Amb n) : harmonic l v ∈ symTraceless n l := by
  unfold harmonic
  exact Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)

theorem harmonic_rotSpin (hn : 2 ≤ n) (l : ℕ) (u : Amb n ≃ₗᵢ[ℝ] Amb n) (e : Sph n) :
    harmonic l (rotSpin u e : Amb n) = tensorRot u (harmonic l (e : Amb n)) := by
  obtain ⟨P, c, hP⟩ := Bg.Harmonics.proof n l hn
  rw [← (Bg.HarmonicDefs.proof n l P c hP).2 (rotSpin u e),
    ← (Bg.HarmonicDefs.proof n l P c hP).2 e]
  exact Bg.Harmonics.harmonic_rotate P c hP u e

/-- The action of a rotation on tensors as a continuous linear map. -/
@[expose] noncomputable def rotL (u : Amb n ≃ₗᵢ[ℝ] Amb n) : Tensor n l →L[ℝ] Tensor n l :=
  LinearMap.toContinuousLinearMap
    { toFun := tensorRot u
      map_add' := fun a b => by
        ext i
        simp [tensorRot, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        ext i
        simp [tensorRot, Finset.mul_sum, mul_assoc] }

theorem rotL_apply (u : Amb n ≃ₗᵢ[ℝ] Amb n) (T : Tensor n l) : rotL u T = tensorRot u T := rfl

theorem chord_rot (u : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site R R) n) (e : Bond R) :
    chord (rotConfig u q) e = chord q e := by
  unfold chord rotConfig rotSpin
  simp only [← map_sub, LinearIsometryEquiv.norm_map]

theorem chord_cont (e : Bond R) : Continuous fun q : Config (Site R R) n => chord q e := by
  unfold chord
  exact ((continuous_subtype_val.comp (continuous_apply e.1)).sub
    (continuous_subtype_val.comp (continuous_apply e.tip))).norm

/-! ### Patches -/

/-- The fields whose chords on the patch of radius `m` about `x` are below `c`. -/
@[expose] def Near (m : ℕ) (c : ℝ) (x : Site R R) : Set (Config (Site R R) n) :=
  {q | ∀ e : Bond R, e.1 ∈ Compact.ball x m → e.tip ∈ Compact.ball x m → chord q e < c}

theorem isOpen_near [NeZero R] (m : ℕ) (c : ℝ) (x : Site R R) :
    IsOpen (Near m c x : Set (Config (Site R R) n)) := by
  have h : (Near m c x : Set (Config (Site R R) n)) = ⋂ e : Bond R,
      ⋂ (_ : e.1 ∈ Compact.ball x m), ⋂ (_ : e.tip ∈ Compact.ball x m), {q | chord q e < c} := by
    ext q
    simp [Near]
  rw [h]
  exact isOpen_iInter_of_finite fun e => isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (chord_cont e) continuous_const

theorem mem_ball_shift [NeZero R] {x z a : Site R R} {r : ℕ} :
    z - a ∈ Compact.ball x r ↔ z ∈ Compact.ball (x + a) r := by
  rw [← mem_ball_add (a := a), sub_add_cancel]

theorem chord_sub (q : Config (Site R R) n) (a : Site R R) (e : Bond R) :
    chord (fun z => q (z - a)) e = chord q (e.1 - a, e.2) := by
  simp only [chord, Bond.tip, add_sub_right_comm]

theorem tip_sub (a : Site R R) (e : Bond R) : Bond.tip (e.1 - a, e.2) = e.tip - a := by
  simp only [Bond.tip, sub_add_eq_add_sub]

/-- A condition on the chords of a patch is translation invariant. -/
theorem forall_patch_translate [NeZero R] (P : ℝ → Prop) (m : ℕ) (x a : Site R R)
    (q : Config (Site R R) n) :
    (∀ e : Bond R, e.1 ∈ Compact.ball (x + a) m → e.tip ∈ Compact.ball (x + a) m →
        P (chord (fun z => q (z - a)) e)) ↔
      ∀ e : Bond R, e.1 ∈ Compact.ball x m → e.tip ∈ Compact.ball x m → P (chord q e) := by
  constructor
  · intro h e h1 h2
    have htip : Bond.tip (e.1 + a, e.2) = e.tip + a := by
      simp only [Bond.tip, add_right_comm]
    have he : ((e.1 + a - a, e.2) : Bond R) = e := by rw [add_sub_cancel_right]
    have h3 := h (e.1 + a, e.2) (mem_ball_add.2 h1) (by rw [htip]; exact mem_ball_add.2 h2)
    rwa [chord_sub, he] at h3
  · intro h e h1 h2
    rw [chord_sub]
    refine h _ (mem_ball_shift.2 h1) ?_
    rw [tip_sub]
    exact mem_ball_shift.2 h2

theorem self_mem_ball [NeZero R] (x : Site R R) (m : ℕ) : x ∈ Compact.ball x m :=
  mem_ball_of_dist (by simp [siteDist])

/-! ### Test families -/

/-- What passes through a step: a bounded measurable family of local, symmetric traceless,
rotation and (in the averaged modes) translation covariant tensors. -/
structure Test (m : ℕ) (B : ℝ) (τr : Bool)
    (f : Site R R → Config (Site R R) n → Tensor n l) : Prop where
  meas : ∀ x, Measurable (f x)
  bound : ∀ x q, ‖f x q‖ ≤ B
  loc : ∀ x q q', EqOn q q' (Compact.ball x m) → f x q = f x q'
  sym : ∀ x q, f x q ∈ symTraceless n l
  rot : ∀ x q (u : Amb n ≃ₗᵢ[ℝ] Amb n), f x (rotConfig u q) = tensorRot u (f x q)
  trans : τr = true → ∀ x a q, f (x + a) (fun z => q (z - a)) = f x q

/-- The alignment coefficient, read off the constant field `e₀`. -/
@[expose] noncomputable def coeffOf (e₀ : Sph n) (H : Config (Site R R) n → Tensor n l) : ℝ :=
  inner ℝ (harmonic l (e₀ : Amb n)) (H fun _ => e₀)

theorem Test.const {m : ℕ} {B : ℝ} {τr : Bool} {f : Site R R → Config (Site R R) n → Tensor n l}
    (h : Test m B τr f) (hn : 2 ≤ n) (e₀ e : Sph n) (x : Site R R) :
    f x (fun _ => e) = coeffOf e₀ (f x) • harmonic l (e : Amb n) :=
  SpinContraction.alignment_coefficient hn e₀ (fun v => f x fun _ => v) (fun _ => h.sym _ _)
    (fun u v => h.rot x (fun _ => v) u) e

theorem Test.coeff_trans {m : ℕ} {B : ℝ} {τr : Bool}
    {f : Site R R → Config (Site R R) n → Tensor n l} (h : Test m B τr f) (hτ : τr = true)
    (e₀ : Sph n) (x a : Site R R) : coeffOf e₀ (f (x + a)) = coeffOf e₀ (f x) := by
  unfold coeffOf
  rw [h.trans hτ x a fun _ => e₀]

/-! ### The cutoff of the remainder -/

@[expose] noncomputable def patchCut [NeZero R] (χ : PassProfile 1 2) (m : ℕ) (ε : ℝ)
    (x : Site R R) (q : Config (Site R R) n) : ℝ := by
  classical
  exact ∏ e ∈ (Finset.univ.filter fun e : Bond R =>
    e.1 ∈ Compact.ball x m ∧ e.tip ∈ Compact.ball x m), χ.f (chord q e / ε)

/-- The alignment part plus the cut remainder. -/
@[expose] noncomputable def cut [NeZero R] (χ : PassProfile 1 2) (m : ℕ) (ε : ℝ) (e₀ : Sph n)
    (f : Site R R → Config (Site R R) n → Tensor n l) (x : Site R R)
    (q : Config (Site R R) n) : Tensor n l :=
  coeffOf e₀ (f x) • harmonic l (q x : Amb n) +
    patchCut χ m ε x q • (f x q - coeffOf e₀ (f x) • harmonic l (q x : Amb n))

section Cut

variable [NeZero R] (χ : PassProfile 1 2) (m : ℕ) (ε : ℝ)

theorem patchCut_mem (x : Site R R) (q : Config (Site R R) n) :
    0 ≤ patchCut χ m ε x q ∧ patchCut χ m ε x q ≤ 1 := by
  unfold patchCut
  exact ⟨Finset.prod_nonneg fun e _ => (χ.bounds _).1,
    Finset.prod_le_one₀ (fun e _ => (χ.bounds _).1) fun e _ => (χ.bounds _).2⟩

theorem patchCut_meas (x : Site R R) : Measurable (patchCut (n := n) χ m ε x) := by
  unfold patchCut
  exact Finset.measurable_prod _ fun e _ => χ.smooth.continuous.measurable.comp
    ((chord_cont e).measurable.div_const ε)

theorem patchCut_loc (x : Site R R) {q q' : Config (Site R R) n}
    (h : EqOn q q' (Compact.ball x m)) : patchCut χ m ε x q = patchCut χ m ε x q' := by
  classical
  unfold patchCut
  refine Finset.prod_congr rfl fun e he => ?_
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 he).2
  unfold chord
  rw [h h1, h h2]

theorem patchCut_rot (x : Site R R) (q : Config (Site R R) n) (u : Amb n ≃ₗᵢ[ℝ] Amb n) :
    patchCut χ m ε x (rotConfig u q) = patchCut χ m ε x q := by
  unfold patchCut
  simp only [chord_rot]

theorem patchCut_trans (x a : Site R R) (q : Config (Site R R) n) :
    patchCut χ m ε (x + a) (fun z => q (z - a)) = patchCut χ m ε x q := by
  classical
  unfold patchCut
  refine Finset.prod_equiv ((Equiv.subRight a).prodCongr (Equiv.refl _)) (fun e => ?_)
    (fun e _ => ?_)
  · have h : ((Equiv.subRight a).prodCongr (Equiv.refl (Fin 2))) e = (e.1 - a, e.2) := rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, tip_sub, mem_ball_shift]
  · rw [chord_sub]
    rfl

theorem Test.cut {B : ℝ} {τr : Bool} {f : Site R R → Config (Site R R) n → Tensor n l}
    (h : Test m B τr f) (hn : 2 ≤ n) (e₀ : Sph n) : Test m B τr (cut χ m ε e₀ f) where
  meas x := by
    have hc : Continuous fun q : Config (Site R R) n =>
        coeffOf e₀ (f x) • harmonic l (q x : Amb n) :=
      ((PointPositive.continuous_harmonic_sphere hn l).comp
        (continuous_apply x)).const_smul (coeffOf e₀ (f x))
    have hH := hc.measurable
    exact hH.add ((patchCut_meas χ m ε x).smul ((h.meas x).sub hH))
  bound x q := by
    obtain ⟨h0, h1⟩ := patchCut_mem χ m ε x q
    set π := patchCut χ m ε x q with hπ
    set H := coeffOf e₀ (f x) • harmonic l (q x : Amb n) with hH
    have hHB : ‖H‖ ≤ B := by
      rw [hH, ← h.const hn e₀ (q x) x]
      exact h.bound _ _
    have he : CalCancelRecursion.cut χ m ε e₀ f x q = (1 - π) • H + π • f x q := by
      unfold CalCancelRecursion.cut
      rw [← hπ, ← hH, smul_sub, sub_smul, one_smul]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    have key : ∀ (t : ℝ) (v : Tensor n l), 0 ≤ t → ‖v‖ ≤ B → ‖t • v‖ ≤ t * B := by
      intro t v ht hv
      rw [norm_smul, Real.norm_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left hv ht
    have a1 := key (1 - π) H (sub_nonneg.2 h1) hHB
    have a2 := key π (f x q) h0 (h.bound x q)
    linarith
  loc x q q' hq := by
    unfold CalCancelRecursion.cut
    rw [h.loc x q q' hq, patchCut_loc χ m ε x hq, hq (self_mem_ball x m)]
  sym x q := by
    have hH := Submodule.smul_mem _ (coeffOf e₀ (f x)) (harmonic_mem l (q x : Amb n))
    exact add_mem hH (Submodule.smul_mem _ _ (sub_mem (h.sym x q) hH))
  rot x q u := by
    have e1 : harmonic l (rotConfig u q x : Amb n) = rotL u (harmonic l (q x : Amb n)) :=
      harmonic_rotSpin hn l u (q x)
    have e2 : f x (rotConfig u q) = rotL u (f x q) := h.rot x q u
    unfold CalCancelRecursion.cut
    rw [← rotL_apply, map_add, map_smul, map_smul, map_sub, map_smul, patchCut_rot, e1, e2]
  trans hτ x a q := by
    unfold CalCancelRecursion.cut
    rw [h.coeff_trans hτ, h.trans hτ, patchCut_trans]
    simp only [add_sub_cancel_right]

end Cut

/-! ### The retracted first test -/

/-- The first test: `F` after the retraction onto the patch, on fields which are good there. -/
@[expose] noncomputable def first (m : ℕ) (c : ℝ)
    (F : Site R R → Config (Site R R) n → Tensor n l) (x : Site R R)
    (q : Config (Site R R) n) : Tensor n l := by
  classical
  exact if ∀ e : Bond R, e.1 ∈ Compact.ball x m → e.tip ∈ Compact.ball x m → chord q e ≤ c
    then F x (fun z => q (ret m x z)) else 0

theorem test_first [NeZero R] {m : ℕ} (hR : 3 ≤ R) (hm : 4 * m ≤ R) {c B : ℝ} (hB : 0 ≤ B)
    {τr : Bool} {F : Site R R → Config (Site R R) n → Tensor n l}
    (Sup : Set (Config (Site R R) n))
    (hsup : ∀ x q, (∀ e : Bond R, e.1 ∈ Compact.ball x m → e.tip ∈ Compact.ball x m →
      chord q e ≤ c) → (fun z => q (ret m x z)) ∈ Sup)
    (hmeas : ∀ x, Measurable (F x))
    (hF : ∀ x, ∀ V ∈ Sup, ‖F x V‖ ≤ B ∧ F x V ∈ symTraceless n l ∧
      ∀ u : Amb n ≃ₗᵢ[ℝ] Amb n, F x (rotConfig u V) = tensorRot u (F x V))
    (htr : τr = true → ∀ x a, ∀ V ∈ Sup, F (x + a) (fun z => V (z - a)) = F x V) :
    Test m B τr (first m c F) where
  meas x := by
    classical
    unfold first
    refine Measurable.ite ?_ ((hmeas x).comp
      (continuous_pi fun z => continuous_apply (ret m x z)).measurable) measurable_const
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => measurableSet_le (chord_cont e).measurable measurable_const
  bound x q := by
    unfold first
    split
    · rename_i h
      exact (hF x _ (hsup x q h)).1
    · simpa using hB
  loc x q q' hq := by
    classical
    have hc : (∀ e : Bond R, e.1 ∈ Compact.ball x m → e.tip ∈ Compact.ball x m →
          chord q e ≤ c) ↔
        ∀ e : Bond R, e.1 ∈ Compact.ball x m → e.tip ∈ Compact.ball x m → chord q' e ≤ c := by
      refine forall_congr' fun e => forall_congr' fun h1 => forall_congr' fun h2 => ?_
      unfold chord
      rw [hq h1, hq h2]
    have hr : (fun z => q (ret m x z)) = fun z => q' (ret m x z) :=
      funext fun z => hq (ret_mem hR hm x z)
    unfold first
    rw [hr]
    by_cases h : ∀ e : Bond R, e.1 ∈ Compact.ball x m → e.tip ∈ Compact.ball x m → chord q' e ≤ c
    · rw [ite_eq_left (hc.2 h), ite_eq_left h]
    · rw [ite_eq_right fun h' => h (hc.1 h'), ite_eq_right h]
  sym x q := by
    unfold first
    split
    · rename_i h
      exact (hF x _ (hsup x q h)).2.1
    · exact zero_mem _
  rot x q u := by
    classical
    unfold first
    simp only [chord_rot]
    split
    · rename_i h
      exact (hF x _ (hsup x q h)).2.2 u
    · exact (map_zero (rotL (l := l) u)).symm
  trans hτ x a q := by
    classical
    have hr : (fun z => q (ret m (x + a) z - a)) = fun z => q (ret m x (z - a)) := by
      funext z
      rw [ret_add, add_sub_cancel_right]
    unfold first
    simp only [forall_patch_translate (fun t => t ≤ c), hr]
    split
    · rename_i h
      exact htr hτ x a _ (hsup x q h)
    · rfl

end SigmaModel.CalCancelRecursion
