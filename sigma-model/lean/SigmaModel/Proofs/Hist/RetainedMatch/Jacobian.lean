module

public import SigmaModel.Defs.Moves.Rules
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# HistoryRetainedMatch: locality of area Jacobians (P2:L1722, L1787)

The area Jacobian of a map which fixes all spins outside a set is the
determinant of its derivative in the spins of the set. Two such maps which
correspond on matching sets have equal Jacobians.
-/

@[expose] public section

open SigmaModel.Compact
open scoped Topology

namespace SigmaModel.HistoryRetainedMatch

noncomputable section

section Det

variable {Z E : Type*} [Finite Z] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  (M : Z → Prop) [DecidablePred M]

/-- Extension by zero from the coordinates in `M`. -/
def ext0 : ({z // M z} → E) →ₗ[ℝ] (Z → E) where
  toFun u z := if h : M z then u ⟨z, h⟩ else 0
  map_add' u v := by
    funext z
    by_cases h : M z <;> simp [h]
  map_smul' a u := by
    funext z
    by_cases h : M z <;> simp [h]

/-- The determinant of a map which is the identity in the other coordinates. -/
theorem det_fixed (L : (Z → E) →ₗ[ℝ] (Z → E)) (hL : ∀ v z, ¬M z → L v z = v z) :
    LinearMap.det L =
      LinearMap.det ((LinearMap.funLeft ℝ E (Subtype.val : {z // M z} → Z)) ∘ₗ L ∘ₗ ext0 M) := by
  set B := (LinearMap.funLeft ℝ E (Subtype.val : {z // M z} → Z)) ∘ₗ L ∘ₗ ext0 M with hB
  let V : Submodule ℝ (Z → E) :=
    { carrier := {v | ∀ z, ¬M z → v z = 0}
      add_mem' := fun ha hb z hz => by simp [ha z hz, hb z hz]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun a v hv z hz => by simp [hv z hz] }
  have hV : V ≤ V.comap L := fun v hv z hz => (hL v z hz).trans (hv z hz)
  have hq : V.mapQ V L hV = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    induction x using Submodule.Quotient.induction_on with
    | _ v =>
      rw [Submodule.mapQ_apply, LinearMap.id_apply, Submodule.Quotient.eq]
      intro z hz
      rw [Pi.sub_apply, hL v z hz, sub_self]
  have hmem : ∀ u, ext0 (E := E) M u ∈ V := fun u z hz => dite_eq_right hz
  let ψ : ({z // M z} → E) ≃ₗ[ℝ] V :=
    { toFun := fun u => ⟨ext0 M u, hmem u⟩
      map_add' := fun u v => Subtype.ext (map_add _ u v)
      map_smul' := fun a u => Subtype.ext (map_smul _ a u)
      invFun := fun v z => v.val z.val
      left_inv := fun u => funext fun z => dite_eq_left z.2
      right_inv := fun v => by
        refine Subtype.ext (funext fun z => ?_)
        by_cases h : M z
        · exact dite_eq_left h
        · exact (dite_eq_right h).trans (v.2 z h).symm }
  have hr : L.restrict hV = (ψ.toLinearMap ∘ₗ B) ∘ₗ ψ.symm.toLinearMap := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    have hv : ext0 M (ψ.symm v) = v.val := congrArg Subtype.val (ψ.apply_symm_apply v)
    change L v.val = ext0 M (fun z => L (ext0 M (ψ.symm v)) z.val)
    rw [hv]
    funext z
    change L v.val z = if h : M z then L v.val z else 0
    split_ifs with h
    · rfl
    · exact (hV v.2) z h
  rw [L.det_eq_det_mul_det V hV, hq, LinearMap.det_id, mul_one, hr, LinearMap.comp_assoc,
    LinearMap.det_conj]

end Det

variable {Z Z' : Type*} {n : ℕ}

private theorem isOpen_nonzero [Finite Z] : IsOpen {v : Z → Amb n | ∀ z, v z ≠ 0} := by
  have : {v : Z → Amb n | ∀ z, v z ≠ 0} = ⋂ z, {v | v z ≠ 0} := by
    ext v
    simp
  rw [this]
  exact isOpen_iInter_of_finite fun z => isOpen_ne_fun (continuous_apply z) continuous_const

/-- The radial lift of a smooth map is differentiable off the zero vectors. -/
theorem differentiableAt_radial [Fintype Z] {Φ : Config Z n → Config Z n}
    (hΦ : ∀ z, ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun r => (Φ r z : Amb n)))
      (ambientChart Set.univ)) {v : Z → Amb n} (hv : ∀ z, v z ≠ 0) :
    DifferentiableAt ℝ (radialMap Φ) v := by
  refine differentiableAt_pi.2 fun z => ?_
  have ho : ambientChart (Set.univ : Set (Config Z n)) ∈ 𝓝 v := by
    refine Filter.mem_of_superset (isOpen_nonzero.mem_nhds hv) fun w hw => ?_
    exact ⟨hw, trivial⟩
  have h1 := ((hΦ z).contDiffAt ho).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun w : Z → Amb n => ‖w z‖) v :=
    DifferentiableAt.norm ℝ (differentiableAt_apply z v) (hv z)
  exact h2.smul h1

theorem radialMap_apply_of_ne (Φ : Config Z n → Config Z n) {v : Z → Amb n}
    (hv : ∀ z, v z ≠ 0) (z : Z) :
    radialMap Φ v z = ‖v z‖ • (Φ (fun x => unitSpin (v x) (hv x)) z : Amb n) := by
  unfold radialMap normalizedExtension
  rw [dite_eq_left hv]

private theorem coe_ne (s : Sph n) : (s : Amb n) ≠ 0 := fun h => by
  have h1 := norm_eq_of_mem_sphere s
  rw [h] at h1
  simp at h1

private theorem unitSpin_coe (s : Sph n) (h : (s : Amb n) ≠ 0) : unitSpin (s : Amb n) h = s := by
  apply Subtype.ext
  change ‖(s : Amb n)‖⁻¹ • (s : Amb n) = s
  rw [norm_eq_of_mem_sphere, inv_one, one_smul]

private theorem unitSpin_congr {a b : Amb n} (h : a = b) (ha : a ≠ 0) (hb : b ≠ 0) :
    unitSpin a ha = unitSpin b hb := by
  subst h
  rfl

/-- The configuration with the spins of `M` replaced. -/
def glueM (M : Z → Prop) [DecidablePred M] (u : {z // M z} → Sph n) (q : Config Z n) :
    Config Z n :=
  fun z => if h : M z then u ⟨z, h⟩ else q z

/-- The same with arbitrary vectors in the spins of `M`. -/
def glueA (M : Z → Prop) [DecidablePred M] (q : Config Z n) (u : {z // M z} → Amb n) :
    Z → Amb n :=
  fun z => if h : M z then u ⟨z, h⟩ else (q z : Amb n)

private theorem glueA_ne (M : Z → Prop) [DecidablePred M] (q : Config Z n)
    {u : {z // M z} → Amb n} (hu : ∀ m, u m ≠ 0) (z : Z) : glueA M q u z ≠ 0 := by
  unfold glueA
  split_ifs
  · exact hu _
  · exact coe_ne _

private theorem unit_glueA (M : Z → Prop) [DecidablePred M] (q : Config Z n)
    {u : {z // M z} → Amb n} (hu : ∀ m, u m ≠ 0) (hg : ∀ z, glueA M q u z ≠ 0) :
    (fun x => unitSpin (glueA M q u x) (hg x)) =
      glueM M (fun m => unitSpin (u m) (hu m)) q := by
  funext z
  unfold glueM
  split_ifs with h
  · exact unitSpin_congr (dite_eq_left h) _ _
  · exact (unitSpin_congr (dite_eq_right h) _ (coe_ne _)).trans (unitSpin_coe _ _)

/-- The derivative in the coordinates of `M`. -/
private theorem areaJac_block [Fintype Z] (M : Z → Prop) [DecidablePred M]
    {Φ : Config Z n → Config Z n}
    (hΦ : ∀ z, ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun r => (Φ r z : Amb n)))
      (ambientChart Set.univ)) (hfix : ∀ r z, ¬M z → Φ r z = r z) (q : Config Z n) :
    ∃ B : ({z // M z} → Amb n) →L[ℝ] ({z // M z} → Amb n),
      areaJac Φ q = |LinearMap.det B.toLinearMap| ∧
      HasFDerivAt (fun u : {z // M z} → Amb n => fun m => radialMap Φ (glueA M q u) m.val) B
        (fun m => (q m.val : Amb n)) := by
  set v : Z → Amb n := fun z => q z with hv
  have hne : ∀ z, v z ≠ 0 := fun z => coe_ne (q z)
  set L := fderiv ℝ (radialMap Φ) v with hL
  have hd : HasFDerivAt (radialMap Φ) L v := (differentiableAt_radial hΦ hne).hasFDerivAt
  have hLfix : ∀ w z, ¬M z → L w z = w z := by
    intro w z hz
    have h1 : HasFDerivAt (fun x : Z → Amb n => radialMap Φ x z)
        ((ContinuousLinearMap.proj (R := ℝ) z).comp L) v :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Z => Amb n) z).hasFDerivAt.comp v hd
    have h2 : HasFDerivAt (fun x : Z → Amb n => radialMap Φ x z)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Z => Amb n) z) v := by
      refine (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Z => Amb n)
        z).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_nonzero.mem_nhds hne] with x hx
      rw [radialMap_apply_of_ne Φ hx, hfix _ _ hz]
      change ‖x z‖ • (‖x z‖⁻¹ • x z) = x z
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hx z)), one_smul]
    exact congrArg (fun T => T w) (h1.unique h2)
  set J : ({z // M z} → Amb n) →L[ℝ] (Z → Amb n) := LinearMap.toContinuousLinearMap (ext0 M)
  set Q : (Z → Amb n) →L[ℝ] ({z // M z} → Amb n) := LinearMap.toContinuousLinearMap
    (LinearMap.funLeft ℝ (Amb n) (Subtype.val : {z // M z} → Z))
  refine ⟨Q.comp (L.comp J), ?_, ?_⟩
  · unfold areaJac
    rw [← hv, ← hL, det_fixed M L.toLinearMap hLfix]
    rfl
  · have hga : ∀ u, glueA M q u = J u + (fun z => if M z then 0 else v z) := by
      intro u
      funext z
      change (if h : M z then u ⟨z, h⟩ else (q z : Amb n)) =
        (if h : M z then u ⟨z, h⟩ else 0) + if M z then 0 else v z
      by_cases h : M z <;> simp [h, hv]
    have hgd : HasFDerivAt (glueA M q) J (fun m => (q m.val : Amb n)) := by
      have h := J.hasFDerivAt (x := fun m => (q m.val : Amb n))
      have h' := h.add_const (fun z => if M z then 0 else v z)
      exact h'.congr_of_eventuallyEq (Filter.Eventually.of_forall hga)
    have hbase : glueA M q (fun m => (q m.val : Amb n)) = v := by
      funext z
      unfold glueA
      split_ifs <;> rfl
    have h3 : HasFDerivAt (radialMap Φ) L (glueA M q fun m => (q m.val : Amb n)) :=
      hbase.symm ▸ hd
    exact Q.hasFDerivAt.comp _ (h3.comp _ hgd)

/-- Derivatives of maps conjugate near a point have the same determinant. -/
private theorem det_eq_of_conj {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E ≃L[ℝ] F) {H : E → E} {H' : F → F}
    {B : E →L[ℝ] E} {B' : F →L[ℝ] F} {x : E} (hd : HasFDerivAt H B x)
    (hd' : HasFDerivAt H' B' (T x))
    (hev : (fun u => H' (T u)) =ᶠ[𝓝 x] fun u => T (H u)) :
    LinearMap.det B'.toLinearMap = LinearMap.det B.toLinearMap := by
  have h1 : HasFDerivAt (fun u => H' (T u)) (B'.comp T.toContinuousLinearMap) x :=
    hd'.comp x T.hasFDerivAt
  have h2 : HasFDerivAt (fun u => T (H u)) (T.toContinuousLinearMap.comp B) x :=
    T.hasFDerivAt.comp x hd
  have h3 := h1.unique (h2.congr_of_eventuallyEq hev)
  have h4 : B'.toLinearMap =
      (T.toLinearEquiv.toLinearMap ∘ₗ B.toLinearMap) ∘ₗ T.toLinearEquiv.symm.toLinearMap := by
    refine LinearMap.ext fun w => ?_
    have h5 := congrArg (fun S => S (T.symm w)) h3
    change B' (T (T.symm w)) = T (B (T.symm w)) at h5
    rw [T.apply_symm_apply] at h5
    exact h5
  rw [h4, LinearMap.comp_assoc, LinearMap.det_conj]

private theorem radial_glue_eq (M : Z → Prop) (M' : Z' → Prop) [DecidablePred M]
    [DecidablePred M'] (τ : {z // M z} ≃ {z // M' z})
    {Φ : Config Z n → Config Z n} {Φ' : Config Z' n → Config Z' n}
    (q : Config Z n) (q' : Config Z' n)
    (h : ∀ (u : {z // M z} → Sph n) (m : {z // M z}),
      Φ (glueM M u q) m.val = Φ' (glueM M' (fun m' => u (τ.symm m')) q') (τ m).val)
    {u : {z // M z} → Amb n} (hu : ∀ m, u m ≠ 0) (m : {z // M z}) :
    radialMap Φ' (glueA M' q' fun m' => u (τ.symm m')) (τ m).val =
      radialMap Φ (glueA M q u) m.val := by
  have hg := glueA_ne M q hu
  have hg' := glueA_ne M' q' (u := fun m' => u (τ.symm m')) fun _ => hu _
  rw [radialMap_apply_of_ne Φ' hg', radialMap_apply_of_ne Φ hg,
    unit_glueA M q hu hg, unit_glueA M' q' (fun _ => hu _) hg',
    h (fun m => unitSpin (u m) (hu m)) m]
  have en : glueA M' q' (fun m' => u (τ.symm m')) (τ m).val = u m :=
    (dite_eq_left (τ m).2).trans (congrArg u (τ.symm_apply_apply m))
  have en' : glueA M q u m.val = u m := dite_eq_left m.2
  rw [en, en']

/-- Maps which correspond in the moved coordinates have equal area Jacobians. -/
theorem areaJac_eq_of_local [Fintype Z] [Fintype Z'] (M : Z → Prop) (M' : Z' → Prop)
    [DecidablePred M] [DecidablePred M'] (τ : {z // M z} ≃ {z // M' z})
    {Φ : Config Z n → Config Z n} {Φ' : Config Z' n → Config Z' n}
    (hΦ : ∀ z, ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun r => (Φ r z : Amb n)))
      (ambientChart Set.univ))
    (hΦ' : ∀ z, ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun r => (Φ' r z : Amb n)))
      (ambientChart Set.univ))
    (hfix : ∀ r z, ¬M z → Φ r z = r z) (hfix' : ∀ r z, ¬M' z → Φ' r z = r z)
    (q : Config Z n) (q' : Config Z' n) (hq : ∀ m : {z // M z}, q m.val = q' (τ m).val)
    (h : ∀ (u : {z // M z} → Sph n) (m : {z // M z}),
      Φ (glueM M u q) m.val = Φ' (glueM M' (fun m' => u (τ.symm m')) q') (τ m).val) :
    areaJac Φ q = areaJac Φ' q' := by
  obtain ⟨B, hB, hd⟩ := areaJac_block M hΦ hfix q
  obtain ⟨B', hB', hd'⟩ := areaJac_block M' hΦ' hfix' q'
  let T : ({z // M z} → Amb n) ≃L[ℝ] ({z // M' z} → Amb n) :=
    (LinearEquiv.funCongrLeft ℝ (Amb n) τ.symm).toContinuousLinearEquiv
  have hTq : T (fun m => (q m.val : Amb n)) = fun m => (q' m.val : Amb n) := by
    funext m'
    obtain ⟨m, rfl⟩ := τ.surjective m'
    exact (congrArg (fun k : {z // M z} => (q k.val : Amb n)) (τ.symm_apply_apply m)).trans
      (congrArg Subtype.val (hq m))
  have hev : (fun u => (fun m' => radialMap Φ' (glueA M' q' (T u)) m'.val)) =ᶠ[
        𝓝 fun m => (q m.val : Amb n)]
      fun u => T (fun m => radialMap Φ (glueA M q u) m.val) := by
    have hne : ∀ m : {z // M z}, (q m.val : Amb n) ≠ 0 := fun m => coe_ne _
    filter_upwards [isOpen_nonzero.mem_nhds hne] with u hu
    funext m'
    obtain ⟨m, rfl⟩ := τ.surjective m'
    refine (radial_glue_eq M M' τ q q' h hu m).trans ?_
    exact (congrArg (fun k : {z // M z} => radialMap Φ (glueA M q u) k.val)
      (τ.symm_apply_apply m)).symm
  rw [hB, hB', det_eq_of_conj T hd (hTq.symm ▸ hd') hev]

end
end SigmaModel.HistoryRetainedMatch
