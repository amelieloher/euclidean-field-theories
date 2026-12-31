module

public import SigmaModel.Proofs.Compact.Force.Graph
public import SigmaModel.Statements.Compact.Kernels

/-!
# Quartic remainder in the moving tangent graph (P2:L1021–1027, L1040–1047)
-/

public section

open ContinuousLinearMap Filter
open scoped Topology

namespace SigmaModel.CompactForce

open Compact

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

omit [Fintype X] [DecidableEq X] in
theorem normalizedExtension_at_spin {E : Type*} [Zero E] (U : Config X n → E)
    (q : Config X n) : normalizedExtension U (fun x => (q x : Amb n)) = U q := by
  have h (x : X) : (q x : Amb n) ≠ 0 := by
    intro h
    have hn : ‖(q x : Amb n)‖ = 1 := by simp
    rw [h, norm_zero] at hn
    norm_num at hn
  unfold normalizedExtension
  rw [dite_eq_left h]
  congr 1
  funext x
  apply Subtype.ext
  change hat (q x : Amb n) = _
  simp [hat]

theorem normalization_continuousAt {v : Amb n} (hv : v ≠ 0) :
    ContinuousAt (hat (n := n)) v := by
  unfold hat
  exact (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hv)).smul continuousAt_id

theorem ambientChart_nhds {R : ℕ} [NeZero R] (τ : ℝ)
    {q : Config (Site R R) n} (hq : q ∈ chart τ) :
    ambientChart (chart τ) ∈ 𝓝 (fun x => (q x : Amb n)) := by
  let a := fun x => (q x : Amb n)
  have hne (x : Site R R) : a x ≠ 0 := by
    have h : ‖a x‖ = 1 := by simp [a]
    exact norm_ne_zero_iff.mp (by rw [h]; norm_num)
  have h₁ : ∀ᶠ v : Site R R → Amb n in 𝓝 a, ∀ x, v x ≠ 0 := by
    rw [Filter.eventually_all]
    intro x
    exact (continuous_apply x).continuousAt.eventually_ne (hne x)
  have hc (x : Site R R) :
      ContinuousAt (fun v : Site R R → Amb n => hat (v x)) a := by
    have hp : ContinuousAt (fun v : Site R R → Amb n => v x) a :=
      (continuous_apply x).continuousAt
    exact ContinuousAt.comp (f := fun v : Site R R → Amb n => v x)
      (g := hat (n := n)) (normalization_continuousAt (hne x)) hp
  have h₂ : ∀ᶠ v : Site R R → Amb n in 𝓝 a,
      ∀ e : Bond R, ‖hat (v e.1) - hat (v e.tip)‖ < τ := by
    rw [Filter.eventually_all]
    intro e
    apply ((hc e.1).sub (hc e.tip)).norm.eventually_lt continuousAt_const
    simpa [a, hat, chord] using hq e
  filter_upwards [h₁, h₂] with v hv hv'
  exact ⟨hv, hv'⟩

omit [DecidableEq X] in
theorem normalized_spinQuadratic_smooth (K : Matrix X X ℝ) (q : Config X n) :
    ContDiffAt ℝ 2 (normalizedExtension (spinQuadratic K)) (fun x => (q x : Amb n)) := by
  let a := fun x => (q x : Amb n)
  have hne (x : X) : a x ≠ 0 := by
    have h : ‖a x‖ = 1 := by simp [a]
    exact norm_ne_zero_iff.mp (by rw [h]; norm_num)
  let F := fun v : X → Amb n =>
    (∑ x, ∑ y, K x y * inner ℝ (hat (v x)) (hat (v y))) / 2
  have hs (x : X) : ContDiffAt ℝ 2 (fun v : X → Amb n => hat (v x)) a := by
    let P : (X → Amb n) →L[ℝ] Amb n := proj x
    have hp : ContDiffAt ℝ 2 P a := P.contDiff.contDiffAt
    have hn : ContDiffAt ℝ 2 (fun v : X → Amb n => ‖P v‖) a :=
      hp.norm ℝ (hne x)
    exact (hn.inv (norm_ne_zero_iff.mpr (hne x))).smul hp
  have hF : ContDiffAt ℝ 2 F a := by
    dsimp [F]
    apply ContDiffAt.div_const
    apply ContDiffAt.sum
    intro x _
    apply ContDiffAt.sum
    intro y _
    exact contDiffAt_const.mul ((hs x).inner ℝ (hs y))
  have he : normalizedExtension (spinQuadratic K) =ᶠ[𝓝 a] F := by
    have h₁ : ∀ᶠ v : X → Amb n in 𝓝 a, ∀ x, v x ≠ 0 := by
      rw [Filter.eventually_all]
      intro x
      exact (continuous_apply x).continuousAt.eventually_ne (hne x)
    filter_upwards [h₁] with v hv
    simp [normalizedExtension, hv, F, spinQuadratic, unitSpin]
  exact hF.congr_of_eventuallyEq he

theorem normalized_remainder_smooth {R : ℕ} [NeZero R] {τ C rate : ℝ}
    {K : Matrix (Site R R) (Site R R) ℝ} {U : Config (Site R R) n → ℝ}
    (hU : IsRegularEnergy τ C rate U) {q : Config (Site R R) n} (hq : q ∈ chart τ) :
    ContDiffAt ℝ 2 (normalizedExtension (remainder K U))
      (fun x => (q x : Amb n)) := by
  have hu : ContDiffAt ℝ 2 (normalizedExtension U) (fun x => (q x : Amb n)) :=
    (hU.1.contDiffAt (ambientChart_nhds τ hq)).of_le (by simp)
  have hq' := normalized_spinQuadratic_smooth K q
  have he : normalizedExtension (remainder K U) =
      normalizedExtension U - normalizedExtension (spinQuadratic K) := by
    funext v
    by_cases h : ∀ x, v x ≠ 0
    · simp only [normalizedExtension, Pi.sub_apply, dite_eq_left h, remainder]
    · simp only [normalizedExtension, Pi.sub_apply, dite_eq_right h, sub_zero]
  rw [he]
  exact hu.sub hq'

theorem remainder_force {R : ℕ} [NeZero R] {T : Config (Site R R) n}
    {F : Config (Site R R) n → ℝ} (hF : ContDiffAt ℝ 2 (normalizedExtension F)
      (fun x => (T x : Amb n))) {D τ : ℝ}
    (hjet : ∀ x v, ‖v‖ ≤ 1 → |jet F T ![x] ![v]| ≤ D * τ ^ 3)
    (x : Site R R) (v : Bg.SpinTangent (T x)) (hv : ‖v‖ ≤ 1) :
    |fderiv ℝ (normalizedExtension F ∘ movingChart (T := T)) 0 (Pi.single x v)| ≤
      D * τ ^ 3 := by
  have he : movingChart (T := T) 0 = fun x => (T x : Amb n) := by
    funext i
    simp [movingChart, Bg.spinGraphChart]
  rw [fderiv_comp 0 (he ▸ hF.differentiableAt (by decide))
    ((graph_smooth (T := T) (z := 0) (by simp)).differentiableAt (by decide)),
    comp_apply, graph_single_velocity 0 (by simp), he]
  simpa [jet, iteratedFDeriv_one_apply] using hjet x (v : Amb n) hv

theorem remainder_hessian {R : ℕ} [NeZero R] {T : Config (Site R R) n}
    {q : Config (Site R R) n} {F : Config (Site R R) n → ℝ}
    {z : TangentCoords T} (hq : ∀ x, (q x : Amb n) = movingChart z x)
    (hF : ContDiffAt ℝ 2 (normalizedExtension F) (movingChart z))
    {D τ η : ℝ} (hD : 0 ≤ D) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hz : ∀ x, ‖z x‖ ≤ τ / 32)
    (hjet₁ : ∀ x v, ‖v‖ ≤ 1 → |jet F q ![x] ![v]| ≤ D * τ ^ 3)
    (hjet₂ : ∀ x y v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      |jet F q ![x,y] ![v,w]| ≤ D * τ ^ 2 * Real.exp (-η * siteDist x y))
    (x y : Site R R) (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y))
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |iteratedFDeriv ℝ 2 (normalizedExtension F ∘ movingChart (T := T)) z
      ![Pi.single x v, Pi.single y w]| ≤ 8 * D * τ ^ 2 * Real.exp (-η * siteDist x y) := by
  let V := (v : Amb n) -
        (inner ℝ (z x) v / Real.sqrt (1 - ‖z x‖ ^ 2)) • (T x : Amb n)
  let W := (w : Amb n) -
        (inner ℝ (z y) w / Real.sqrt (1 - ‖z y‖ ^ 2)) • (T y : Amb n)
  have hz' (x : Site R R) : ‖z x‖ ≤ 1 / 2 := (hz x).trans (by linarith)
  have hz'' (x : Site R R) : ‖z x‖ < 1 := (hz' x).trans_lt (by norm_num)
  have hV : ‖V‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have h := graph_velocity_correction x v (hz' x) hv
    dsimp [V]
    rw [norm_smul, Real.norm_eq_abs, show ‖(T x : Amb n)‖ = 1 by simp, mul_one]
    change ‖v‖ + |inner ℝ (z x) v / Real.sqrt (1 - ‖z x‖ ^ 2)| ≤ 2
    linarith [hz' x]
  have hW : ‖W‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have h := graph_velocity_correction y w (hz' y) hw
    dsimp [W]
    rw [norm_smul, Real.norm_eq_abs, show ‖(T y : Amb n)‖ = 1 by simp, mul_one]
    change ‖w‖ + |inner ℝ (z y) w / Real.sqrt (1 - ‖z y‖ ^ 2)| ≤ 2
    linarith [hz' y]
  rw [second_comp_apply (graph_smooth hz'') hF, graph_single_velocity z hz'',
    graph_single_velocity z hz'']
  change |iteratedFDeriv ℝ 2 (normalizedExtension F) (movingChart z)
      ![Pi.single x V, Pi.single y W] + fderiv ℝ (normalizedExtension F) (movingChart z)
      (iteratedFDeriv ℝ 2 movingChart z ![Pi.single x v, Pi.single y w])| ≤ _
  have he : movingChart z = fun x => (q x : Amb n) := (funext hq).symm
  rw [he]
  have h₂ := hjet₂ x y ((1 / 2 : ℝ) • V) ((1 / 2 : ℝ) • W)
    (by rw [norm_smul]; norm_num; linarith) (by rw [norm_smul]; norm_num; linarith)
  have h₂' : |iteratedFDeriv ℝ 2 (normalizedExtension F) (fun x => (q x : Amb n))
      ![Pi.single x V, Pi.single y W]| ≤ 4 * D * τ ^ 2 * Real.exp (-η * siteDist x y) := by
    unfold jet at h₂
    have hvec : (fun j : Fin 2 => Pi.single (![x,y] j) (![ (1 / 2 : ℝ) • V,
        (1 / 2 : ℝ) • W] j)) = fun j => (1 / 2 : ℝ) • (![Pi.single x V, Pi.single y W] :
          Fin 2 → Site R R → Amb n) j := by
      funext j
      fin_cases j <;> simp [Pi.single_smul]
    rw [hvec, ContinuousMultilinearMap.map_smul_univ] at h₂
    norm_num [abs_mul, Fin.prod_univ_two] at h₂
    rw [← neg_mul] at h₂
    change 1 / 4 * |iteratedFDeriv ℝ 2 (normalizedExtension F)
      (fun x => (q x : Amb n)) ![Pi.single x V, Pi.single y W]| ≤
      D * τ ^ 2 * Real.exp (-η * siteDist x y) at h₂
    linarith
  obtain ⟨a, ha, hacc⟩ := graph_single_acceleration z hz' x y v w hv hw
  rw [hacc]
  by_cases hxy : x = y
  · subst y
    rw [ite_eq_left rfl]
    have h₁ := hjet₁ x (T x : Amb n) (by simp)
    unfold jet at h₁
    simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero] at h₁
    have h₁' : |fderiv ℝ (normalizedExtension F) (fun x => (q x : Amb n))
        (Pi.single x (a • (T x : Amb n)))| ≤ 4 * D * τ ^ 3 := by
      rw [Pi.single_smul, map_smul, smul_eq_mul, abs_mul]
      exact (mul_le_mul ha h₁ (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    have hh := (abs_add_le _ _).trans (add_le_add h₂' h₁')
    simp only [siteDist, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, add_zero,
      Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at hh ⊢
    nlinarith [mul_nonneg hD (show 0 ≤ τ ^ 2 * (1 - τ) by positivity)]
  · rw [ite_eq_right hxy, map_zero, add_zero]
    exact h₂'.trans (by gcongr; norm_num)

end
end SigmaModel.CompactForce

