module

public import SigmaModel.Proofs.Cluster.Grid.LabelAction
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.ProductMeasure

/-!
# ScreenLabelEnergy

L6147–L6153. A uniform label shift acts by a simultaneous spin rotation.
Assigning positive bonds to the cells of their starting sites gives a product of cell integrals.
The coordinate reduction follows `Proofs/Cluster/Grid/Cells.lean`, and the product
reindexing follows `Proofs/Bg/Laws/Tower/Separated.lean` in this repository.
-/

public section

open MeasureTheory

namespace SigmaModel

noncomputable section

namespace ScreenLabelEnergy

private theorem centered_mod_zero {a S : ℕ} [NeZero (a * S)] (u : ZMod (a * S)) :
    u.valMinAbs % (S : ℤ) = 0 ↔ u.val % S = 0 := by
  rw [ZMod.valMinAbs_def_pos]
  have h : ((a * S : ℕ) : ℤ) % (S : ℤ) = 0 := by simp [Nat.cast_mul]
  split_ifs
  · exact_mod_cast (Iff.rfl : u.val % S = 0 ↔ u.val % S = 0)
  · rw [Int.sub_emod, h, sub_zero, Int.emod_emod]
    exact_mod_cast (Iff.rfl : u.val % S = 0 ↔ u.val % S = 0)

-- The second case also includes the step through the periodic seam.
private theorem coord_step {a S : ℕ} [NeZero (a * S)] (hS : 0 < S) (u : ZMod (a * S)) :
    ((u + 1).val / S = u.val / S) ∨
      ((u + 1).val % S = 0 ∧
        (↑((u + 1).val / S) : ZMod a) = ↑(u.val / S) + 1) := by
  let q := u.val / S
  let r := u.val % S
  have hr : r < S := Nat.mod_lt _ hS
  have hq : q < a := (Nat.div_lt_iff_lt_mul hS).mpr (ZMod.val_lt u)
  have hu : u.val + 1 = S * q + (r + 1) := by
    have := Nat.mod_add_div u.val S
    dsimp only [q, r]
    omega
  have hv : (u + 1).val = (u.val + 1) % (a * S) := by
    have e : u + 1 = ((u.val + 1 : ℕ) : ZMod (a * S)) := by simp
    rw [e, ZMod.val_natCast]
  have hbound : S * (q + 1) ≤ a * S := by
    rw [Nat.mul_comm a S]
    exact Nat.mul_le_mul_left S (by omega)
  by_cases h : r + 1 < S
  · left
    have hlt : u.val + 1 < a * S := by
      rw [Nat.mul_add, Nat.mul_one] at hbound
      omega
    rw [hv, Nat.mod_eq_of_lt hlt, hu, Nat.mul_add_div hS, Nat.div_eq_of_lt h, add_zero]
  · right
    have he : u.val + 1 = S * (q + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    by_cases h' : q + 1 < a
    · have hlt : S * (q + 1) < a * S := by
        rw [Nat.mul_comm a S]
        exact Nat.mul_lt_mul_of_pos_left h' hS
      rw [hv, he, Nat.mod_eq_of_lt hlt, Nat.mul_mod_right,
        Nat.mul_div_cancel_left _ hS, Nat.cast_add, Nat.cast_one]
      exact ⟨rfl, rfl⟩
    · have he' : q + 1 = a := by omega
      rw [hv, he, he', Nat.mul_comm S a, Nat.mod_self, Nat.zero_mod, Nat.zero_div, Nat.cast_zero]
      exact ⟨rfl, by rw [← Nat.cast_one, ← Nat.cast_add, he', ZMod.natCast_self]⟩

private theorem offGrid_iff {a b S : ℕ} [NeZero (a * S)] [NeZero (b * S)]
    (o x : Site (a * S) (b * S)) :
    x ∈ (Finset.univ \ screenGrid o S Finset.univ) ↔
      (x.1 - o.1).val % S ≠ 0 ∧ (x.2 - o.2).val % S ≠ 0 := by
  simp only [Finset.mem_sdiff, screenGrid, Finset.mem_filter, Finset.mem_univ, true_and,
    onScreenGrid, centered_mod_zero, not_or]

private theorem step_owner {a b S : ℕ} [NeZero (a * S)] [NeZero (b * S)]
    (hS : 0 < S) (o x : Site (a * S) (b * S)) (i : Fin 2) :
    let y := x + step (a * S) (b * S) i
    let v := screenOwner a b o S x
    screenOwner a b o S y = v ∨
      (screenOwner a b o S y = v + (1, 0) ∧ (y.1 - o.1).val % S = 0) ∨
      (screenOwner a b o S y = v + (0, 1) ∧ (y.2 - o.2).val % S = 0) := by
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · have h := coord_step hS (x.1 - o.1)
    have hs : step (a * S) (b * S) 0 = (1, 0) := rfl
    dsimp only
    simp only [hs, Prod.fst_add, Prod.snd_add, add_zero, add_sub_right_comm, screenOwner]
    rcases h with h | ⟨hr, hq⟩
    · exact Or.inl (Prod.ext (congrArg (fun m : ℕ => (m : ZMod a)) h) rfl)
    · exact Or.inr (Or.inl ⟨Prod.ext hq (by simp), hr⟩)
  · have h := coord_step hS (x.2 - o.2)
    have hs : step (a * S) (b * S) 1 = (0, 1) := rfl
    dsimp only
    simp only [hs, Prod.fst_add, Prod.snd_add, add_zero, add_sub_right_comm, screenOwner]
    rcases h with h | ⟨hr, hq⟩
    · exact Or.inl (Prod.ext rfl (congrArg (fun m : ℕ => (m : ZMod b)) h))
    · exact Or.inr (Or.inr ⟨Prod.ext (by simp) hq, hr⟩)

private theorem step_owner_of_offGrid {a b S : ℕ} [NeZero (a * S)] [NeZero (b * S)]
    (hS : 0 < S) (o x : Site (a * S) (b * S)) (i : Fin 2)
    (hy : x + step (a * S) (b * S) i ∈ (Finset.univ \ screenGrid o S Finset.univ)) :
    screenOwner a b o S (x + step (a * S) (b * S) i) = screenOwner a b o S x := by
  obtain ⟨hx, hy⟩ := (offGrid_iff _ _).mp hy
  rcases step_owner hS o x i with he | ⟨_, h⟩ | ⟨_, h⟩
  · exact he
  · exact (hx h).elim
  · exact (hy h).elim

private theorem arc_congr_of_owner {a b t w S : ℕ} (o : Site t w) (x : Site t w)
    {v : Site a b} {g h : ScreenLabels (Site a b)} (hv : screenOwner a b o S x = v)
    (hh : ∀ z ∈ screenCorners v, g z = h z) :
    screenArcAt o S g x = screenArcAt o S h x := by
  have h₀ := hh v (by simp [screenCorners])
  have h₁ := hh (v + (1, 0)) (by simp [screenCorners])
  have h₂ := hh (v + (0, 1)) (by simp [screenCorners])
  simp only [screenArcAt, hv, h₀, h₁, h₂]

private theorem arc_congr_at_step {a b S : ℕ} [NeZero (a * S)] [NeZero (b * S)]
    (hS : 0 < S) (o x : Site (a * S) (b * S)) (i : Fin 2)
    {g h : ScreenLabels (Site a b)}
    (hh : ∀ z ∈ screenCorners (screenOwner a b o S x), g z = h z) :
    screenArcAt o S g (x + step (a * S) (b * S) i) =
      screenArcAt o S h (x + step (a * S) (b * S) i) := by
  let v := screenOwner a b o S x
  let y := x + step (a * S) (b * S) i
  change screenArcAt o S g y = screenArcAt o S h y
  have h₁ := hh (v + (1, 0)) (by simp [v, screenCorners])
  have h₂ := hh (v + (0, 1)) (by simp [v, screenCorners])
  have h₃ := hh (v + (1, 1)) (by simp [v, screenCorners])
  have e₁ : v + (1, 0) + (0, 1) = v + (1, 1) := by simp [add_assoc]
  have e₂ : v + (0, 1) + (1, 0) = v + (1, 1) := by simp [add_assoc]
  rcases step_owner hS o x i with he | ⟨he, hr⟩ | ⟨he, hr⟩
  · exact arc_congr_of_owner o y he hh
  · change screenOwner a b o S y = v + (1, 0) at he
    change (y.1 - o.1).val % S = 0 at hr
    simp only [screenArcAt, he, e₁, hr, Nat.cast_zero, zero_div, h₁, h₃]
    split
    · rw [(ScreenLabelAction.proof.1 _ _).1, (ScreenLabelAction.proof.1 _ _).1]
    · rfl
  · change screenOwner a b o S y = v + (0, 1) at he
    change (y.2 - o.2).val % S = 0 at hr
    simp only [screenArcAt, he, ite_eq_left hr, e₂, h₂, h₃]

private def cellSites {α ι : Type} [DecidableEq ι] (R : Finset α)
    (owner : α → ι) (v : ι) : Finset α :=
  R.filter (fun x => owner x = v)

private def cellIndex {α ι : Type} [DecidableEq ι] (R : Finset α) (owner : α → ι) :
    (Σ v, ↥(cellSites R owner v)) ≃ ↥R where
  toFun p := ⟨p.2, (Finset.mem_filter.mp p.2.property).1⟩
  invFun x := ⟨owner x, ⟨x, Finset.mem_filter.mpr ⟨x.property, rfl⟩⟩⟩
  left_inv := by
    rintro ⟨v, x, hx⟩
    obtain ⟨_, e⟩ := Finset.mem_filter.mp hx
    subst v
    rfl
  right_inv _ := rfl

private def splitCells {α ι : Type} [DecidableEq ι] (n : ℕ) (R : Finset α) (owner : α → ι) :
    Config R n ≃ᵐ ((v : ι) → Config (cellSites R owner v) n) :=
  (MeasurableEquiv.piCongrLeft (fun _ => Sph n) (cellIndex R owner)).symm.trans
    (MeasurableEquiv.piCurry (fun _ _ => Sph n))

private theorem splitCells_apply {α ι : Type} [DecidableEq ι] {n : ℕ} {R : Finset α}
    {owner : α → ι} (q : Config R n) (v : ι) (x : cellSites R owner v) :
    splitCells n R owner q v x = q ⟨x, (Finset.mem_filter.mp x.property).1⟩ := rfl

private theorem splitCells_preserving {α ι : Type} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hn : 0 < n) (R : Finset α) (owner : α → ι) :
    MeasurePreserving (splitCells n R owner) (productUnif R n)
      (Measure.pi (fun v => productUnif (cellSites R owner v) n)) := by
  have := isProbabilityMeasure_sphUnif hn
  let e := cellIndex R owner
  let E := MeasurableEquiv.piCongrLeft (fun _ => Sph n) e
  let C := MeasurableEquiv.piCurry (fun v (_ : cellSites R owner v) => Sph n)
  have hE : MeasurePreserving E (productUnif (Σ v, ↥(cellSites R owner v)) n)
      (productUnif R n) := measurePreserving_piCongrLeft (fun _ => sphUnif n) e
  have hC : MeasurePreserving C (productUnif (Σ v, ↥(cellSites R owner v)) n)
      (Measure.pi (fun v => productUnif (cellSites R owner v) n)) := by
    refine ⟨C.measurable, ?_⟩
    simpa only [C, productUnif, Measure.infinitePi_eq_pi] using
      (Measure.infinitePi_map_piCurry (fun v (_ : cellSites R owner v) => sphUnif n))
  exact hC.comp (hE.symm E)

-- Sum each positive bond once. The terminal site may be on the grid of a neighboring cell.
private def cellEnergy {ι : Type} [DecidableEq ι] {n t w : ℕ} [NeZero t] [NeZero w]
    (β : ℝ) (owner : Site t w → ι) (v : ι) (q : Config (Site t w) n) : ℝ :=
  ∑ i : Fin 2, ∑ x ∈ cellSites Finset.univ owner v, bondEnergy β q x i

private theorem continuous_cellEnergy {ι : Type} [DecidableEq ι] {n t w : ℕ}
    [NeZero t] [NeZero w] (β : ℝ) (owner : Site t w → ι) (v : ι) :
    Continuous (cellEnergy β owner v : Config (Site t w) n → ℝ) := by
  unfold cellEnergy bondEnergy
  fun_prop

private theorem cellEnergy_congr {ι : Type} [DecidableEq ι] {n t w : ℕ} [NeZero t] [NeZero w]
    (β : ℝ) (owner : Site t w → ι) (v : ι) {q q' : Config (Site t w) n}
    (h : ∀ x, owner x = v → ∀ i : Fin 2,
      q x = q' x ∧ q (x + step t w i) = q' (x + step t w i)) :
    cellEnergy β owner v q = cellEnergy β owner v q' := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨h₁, h₂⟩ := h x (Finset.mem_filter.mp hx).2 i
  simp only [bondEnergy, h₁, h₂]

private theorem energy_eq_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    {n t w : ℕ} [NeZero t] [NeZero w] (β : ℝ) (owner : Site t w → ι)
    (q : Config (Site t w) n) :
    energyOn β Finset.univ q = ∑ v, cellEnergy β owner v q := by
  unfold energyOn cellEnergy
  simp only [bondsMeeting_univ]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    (Finset.sum_fiberwise Finset.univ owner (fun x => bondEnergy β q x i)).symm

private theorem glue_splitCells {ι : Type} [DecidableEq ι] {n t w : ℕ}
    {R : Finset (Site t w)} {owner : Site t w → ι}
    (q : Config R n) (η : Config (Site t w) n) (v : ι) (x : Site t w)
    (hx : x ∈ R → owner x = v) :
    glue R q η x = glue (cellSites R owner v) (splitCells n R owner q v) η x := by
  by_cases h : x ∈ R
  · have h' : x ∈ cellSites R owner v := Finset.mem_filter.mpr ⟨h, hx h⟩
    rw [glue_of_mem _ _ h, glue_of_mem _ _ h', splitCells_apply]
  · have h' : x ∉ cellSites R owner v := fun hm => h (Finset.mem_filter.mp hm).1
    rw [glue_of_notMem _ _ h, glue_of_notMem _ _ h']

private def cellPartition {ι : Type} [DecidableEq ι] {n t w : ℕ} [NeZero t] [NeZero w]
    (β : ℝ) (R : Finset (Site t w)) (owner : Site t w → ι)
    (η : Config (Site t w) n) (v : ι) : ℝ :=
  ∫ q, Real.exp (-cellEnergy β owner v (glue (cellSites R owner v) q η))
    ∂(productUnif (cellSites R owner v) n)

private theorem integral_exp_pos {ι : Type} [Fintype ι] {n : ℕ} (hn : 0 < n)
    {E : Config ι n → ℝ} (hE : Continuous E) :
    0 < ∫ q, Real.exp (E q) ∂(productUnif ι n) := by
  have := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif ι n) := by unfold productUnif; infer_instance
  have : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hi := (Real.continuous_exp.comp hE).integrable_of_hasCompactSupport
    (μ := productUnif ι n) (HasCompactSupport.of_compactSpace _)
  rw [integral_pos_iff_support_of_nonneg (fun q => (Real.exp_pos (E q)).le) hi]
  simp [Function.support, Real.exp_ne_zero]

-- Every free terminal spin of a bond belongs to the same fiber as its starting site.
private theorem partition_eq_prod {ι : Type} [Fintype ι] [DecidableEq ι]
    {n t w : ℕ} [NeZero t] [NeZero w] (hn : 0 < n) (β : ℝ) (R : Finset (Site t w))
    (owner : Site t w → ι) (η : Config (Site t w) n)
    (hstep : ∀ x (i : Fin 2), x + step t w i ∈ R → owner (x + step t w i) = owner x) :
    (∫ q, Real.exp (-energyOn β Finset.univ (glue R q η)) ∂(productUnif R n)) =
      ∏ v, cellPartition β R owner η v := by
  let w (v : ι) (q : Config (cellSites R owner v) n) :=
    Real.exp (-cellEnergy β owner v (glue (cellSites R owner v) q η))
  have hfactor (q : Config R n) :
      Real.exp (-energyOn β Finset.univ (glue R q η)) =
        ∏ v, w v (splitCells n R owner q v) := by
    rw [energy_eq_sum β owner, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    congr 2
    exact cellEnergy_congr β owner v fun x hx i =>
      ⟨glue_splitCells q η v x (fun _ => hx),
        glue_splitCells q η v _ (fun hy => (hstep x i hy).trans hx)⟩
  simp_rw [hfactor]
  rw [(splitCells_preserving hn R owner).integral_comp' (fun p => ∏ v, w v (p v))]
  have := isProbabilityMeasure_sphUnif hn
  have : ∀ v, SigmaFinite (productUnif (cellSites R owner v) n) := by
    intro v
    unfold productUnif
    infer_instance
  exact integral_fintype_prod_eq_prod w

private theorem axisArc_mul (θ φ : ℝ) :
    screenAxisArc θ * screenAxisArc φ = screenAxisArc (θ + φ) := by
  apply Quaternion.ext
  · simp [screenAxisArc, Real.cos_add]
  · simp [screenAxisArc]
  · simp [screenAxisArc]
  · simp [screenAxisArc, Real.sin_add, add_comm]

private theorem axisArc_add_label (k g : ZMod 4) (θ : ℝ) :
    screenAxisArc (screenLabelAngle (k + g) + θ) =
      screenAxisArc (screenLabelAngle k) * screenAxisArc (screenLabelAngle g + θ) := by
  let j := (k.val + g.val) / 4
  have hnat : (k + g).val + 4 * j = k.val + g.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div _ _
  have hr : (↑(k + g).val : ℝ) + 4 * (j : ℝ) = k.val + (g.val : ℝ) := by
    exact_mod_cast hnat
  have ha : screenLabelAngle k + (screenLabelAngle g + θ) =
      screenLabelAngle (k + g) + θ + (j : ℤ) * (2 * Real.pi) := by
    unfold screenLabelAngle
    push_cast
    linear_combination -(Real.pi / 2) * hr
  rw [axisArc_mul, ha]
  simp only [screenAxisArc, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private theorem edgeArc_shift (k g h : ZMod 4) (τ : ℝ) :
    screenEdgeArc (k + g) (k + h) τ =
      screenAxisArc (screenLabelAngle k) * screenEdgeArc g h τ := by
  simp only [screenEdgeArc, add_sub_add_left_eq_sub]
  exact axisArc_add_label k g _

private theorem arc_shift {a b t w : ℕ} (o x : Site t w) (S : ℕ) (k : ZMod 4)
    (g : ScreenLabels (Site a b)) :
    screenArcAt o S (fun v => k + g v) x =
      screenAxisArc (screenLabelAngle k) * screenArcAt o S g x := by
  dsimp only [screenArcAt]
  split <;> exact edgeArc_shift _ _ _ _

private theorem arc_norm {a b t w : ℕ} (o x : Site t w) (S : ℕ)
    (g : ScreenLabels (Site a b)) : ‖screenArcAt o S g x‖ = 1 := by
  dsimp only [screenArcAt]
  split <;> exact (ScreenLabelAction.proof.1 _ _).2.2 _

private theorem spinAction_val {n : ℕ} (hn : 3 ≤ n) (u : Quaternion ℝ) (hu : ‖u‖ = 1)
    (q : Sph n) : (screenSpinAction hn u q : Amb n) = Bg.quaternionSpin hn u q := by
  obtain ⟨A, hA, _⟩ := (Bg.Quaternion.proof.2.2 n hn).1 u hu
  have he : ‖Bg.quaternionSpin hn u q‖ = 1 := by rw [← hA]; simp
  simp [screenSpinAction, he]

private theorem rotate_shift {n a b t w : ℕ} (hn : 3 ≤ n) (o : Site t w) (S : ℕ)
    (G : Finset (Site t w)) (k : ZMod 4) :
    ∃ A : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ (g : ScreenLabels (Site a b)) (σ : Config G n),
      screenRotate hn o S G (fun v => k + g v) false σ =
        rotConfig A (screenRotate hn o S G g false σ) := by
  let u := screenAxisArc (screenLabelAngle k)
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [← (ScreenLabelAction.proof.1 k k).1]
    exact (ScreenLabelAction.proof.1 k k).2.2 0
  obtain ⟨A, hA, _⟩ := (Bg.Quaternion.proof.2.2 n hn).1 u hu
  refine ⟨A, fun g σ => ?_⟩
  funext x
  apply Subtype.ext
  change (screenSpinAction hn (screenArcAt o S (fun v => k + g v) x) (σ x) : Amb n) =
    A (screenSpinAction hn (screenArcAt o S g x) (σ x))
  rw [spinAction_val hn _ (arc_norm o x S _), arc_shift,
    (Bg.Quaternion.proof.2.2 n hn).2.1 _ _ hu (arc_norm o x S g),
    hA, spinAction_val hn _ (arc_norm o x S g)]

private theorem energy_rot {n t w : ℕ} (β : ℝ) (X : Finset (Site t w))
    (A : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site t w) n) :
    energyOn β X (rotConfig A q) = energyOn β X q := by
  unfold energyOn
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [bondEnergy, rotConfig, rotSpin, ← map_sub, A.norm_map]

private theorem gridDensity_rot {n t w : ℕ} [NeZero t] [NeZero w]
    (β : ℝ) (G : Finset (Site t w)) (η : Config (Site t w) n) (σ : Config G n)
    (A : Amb n ≃ₗᵢ[ℝ] Amb n) :
    screenGridDensity β Finset.univ G η (rotConfig A σ) =
      screenGridDensity β Finset.univ G η σ := by
  let R := Finset.univ \ G
  let w (s : Config G n) (q : Config R n) :=
    Real.exp (-energyOn β Finset.univ (glue R q (glue G s η)))
  have hfill (q : Config R n) :
      glue R (rotConfig A q) (glue G (rotConfig A σ) η) =
        rotConfig A (glue R q (glue G σ η)) := by
    funext x
    by_cases hx : x ∈ G
    · have hr : x ∉ R := by simp [R, hx]
      simp [glue, hx, hr, rotConfig]
    · have hr : x ∈ R := by simp [R, hx]
      simp [glue, hr, rotConfig]
  have hmap : MeasurePreserving (rotConfig A : Config R n → Config R n)
      (productUnif R n) (productUnif R n) := Bg.ProductRotation.proof n (fun _ => A)
  have hc : Continuous (w (rotConfig A σ)) :=
    Real.continuous_exp.comp
      (((continuous_energyOn β Finset.univ).comp (continuous_glue R _)).neg)
  have hi := integral_map (μ := productUnif R n)
    hmap.measurable.aemeasurable hc.measurable.aestronglyMeasurable
  rw [hmap.map_eq] at hi
  have hw (q : Config R n) : w (rotConfig A σ) (rotConfig A q) = w σ q := by
    simp only [w, hfill, energy_rot]
  simp_rw [hw] at hi
  unfold screenGridDensity
  exact congrArg (fun z : ℝ => z / _) hi

private theorem invariant {n a b t w S : ℕ} [NeZero t] [NeZero w] (hn : 3 ≤ n)
    (β : ℝ) (o : Site t w) (η : Config (Site t w) n)
    (σ : Config (screenGrid o S Finset.univ) n) (k : ZMod 4) (g : ScreenLabels (Site a b)) :
    screenLogWeight hn β o S η σ (fun v => k + g v) = screenLogWeight hn β o S η σ g := by
  obtain ⟨A, hA⟩ := rotate_shift hn o S (screenGrid o S Finset.univ) k
  dsimp only [screenLogWeight]
  rw [hA g σ, gridDensity_rot]

private theorem cellPartition_eq_of_agree {ι : Type} [DecidableEq ι]
    {n t w : ℕ} [NeZero t] [NeZero w] (β : ℝ) (R : Finset (Site t w))
    (owner : Site t w → ι) (v : ι) {η ξ : Config (Site t w) n}
    (h : ∀ x, owner x = v → ∀ i : Fin 2,
      η x = ξ x ∧ η (x + step t w i) = ξ (x + step t w i)) :
    cellPartition β R owner η v = cellPartition β R owner ξ v := by
  unfold cellPartition
  apply integral_congr_ae
  filter_upwards with q
  congr 2
  have hg (x : Site t w) (hx : η x = ξ x) :
      glue (cellSites R owner v) q η x = glue (cellSites R owner v) q ξ x := by
    by_cases hm : x ∈ cellSites R owner v <;> simp [glue, hm, hx]
  exact cellEnergy_congr β owner v fun x hx i =>
    ⟨hg x (h x hx i).1, hg _ (h x hx i).2⟩

private theorem glued_rotate_eq {a b n t w S : ℕ} (hn : 3 ≤ n) (o : Site t w)
    (G : Finset (Site t w)) (σ : Config G n) (η : Config (Site t w) n)
    (g h : ScreenLabels (Site a b)) (y : Site t w)
    (hy : screenArcAt o S g y = screenArcAt o S h y) :
    glue G (screenRotate hn o S G g false σ) η y =
      glue G (screenRotate hn o S G h false σ) η y := by
  by_cases hyG : y ∈ G
  · simp [glue, hyG, screenRotate, hy]
  · simp [glue, hyG]

private theorem cellPartition_congr {n a b S : ℕ} [NeZero (a * S)] [NeZero (b * S)]
    (hn : 3 ≤ n) (hS : 0 < S) (β : ℝ) (o : Site (a * S) (b * S))
    (η : Config (Site (a * S) (b * S)) n) (σ : Config (screenGrid o S Finset.univ) n)
    (v : Site a b) (g h : ScreenLabels (Site a b))
    (hh : ∀ z ∈ screenCorners v, g z = h z) :
    let G := screenGrid o S Finset.univ
    let R := Finset.univ \ G
    let owner := screenOwner a b o S
    cellPartition β R owner (glue G (screenRotate hn o S G g false σ) η) v =
      cellPartition β R owner (glue G (screenRotate hn o S G h false σ) η) v := by
  dsimp only
  apply cellPartition_eq_of_agree
  intro x hx i
  have hh' : ∀ z ∈ screenCorners (screenOwner a b o S x), g z = h z := by
    rw [hx]
    exact hh
  exact ⟨glued_rotate_eq hn o _ σ η g h x (arc_congr_of_owner o x hx hh),
    glued_rotate_eq hn o _ σ η g h _ (arc_congr_at_step hS o x i hh')⟩

private theorem decomposition {n a b S : ℕ} [NeZero a] [NeZero b]
    [NeZero (a * S)] [NeZero (b * S)] (hn : 3 ≤ n) (hS : 0 < S)
    (β : ℝ) (o : Site (a * S) (b * S)) (η : Config (Site (a * S) (b * S)) n)
    (σ : Config (screenGrid o S Finset.univ) n) :
    ∃ (C : ℝ) (f : Site a b → ScreenLabels (Site a b) → ℝ),
      (∀ g, screenLogWeight hn β o S η σ g = C + ∑ v, f v g) ∧
      ∀ v g h, (∀ x ∈ screenCorners v, g x = h x) → f v g = f v h := by
  let G := screenGrid o S Finset.univ
  let R := Finset.univ \ G
  let owner := screenOwner a b o S
  let Z := ∫ q, Real.exp (-energyOn β Finset.univ (glue Finset.univ q η))
    ∂(productUnif (↑(Finset.univ : Finset (Site (a * S) (b * S)))) n)
  let ξ (g : ScreenLabels (Site a b)) := glue G (screenRotate hn o S G g false σ) η
  let P (g : ScreenLabels (Site a b)) (v : Site a b) := cellPartition β R owner (ξ g) v
  have hn₀ : 0 < n := by omega
  have hZ : 0 < Z :=
    integral_exp_pos hn₀ ((continuous_energyOn β _).comp (continuous_glue _ η)).neg
  have hP (g : ScreenLabels (Site a b)) (v : Site a b) : 0 < P g v :=
    integral_exp_pos hn₀ ((continuous_cellEnergy β owner v).comp (continuous_glue _ (ξ g))).neg
  refine ⟨-Real.log Z, fun v g => Real.log (P g v), fun g => ?_, fun v g h hh => ?_⟩
  · change Real.log ((∫ q, Real.exp (-energyOn β Finset.univ (glue R q (ξ g)))
        ∂(productUnif R n)) / Z) = _
    rw [partition_eq_prod hn₀ β R owner (ξ g) (step_owner_of_offGrid hS o)]
    rw [Real.log_div (Finset.prod_ne_zero_iff.mpr fun v _ => (hP g v).ne') hZ.ne',
      Real.log_prod (fun v _ => (hP g v).ne')]
    simp only [sub_eq_add_neg, add_comm]
  · exact congrArg Real.log (cellPartition_congr hn hS β o η σ v g h hh)

end ScreenLabelEnergy

theorem ScreenLabelEnergy.proof : ScreenLabelEnergy.Stmt := by
  intro n a b t w S _ _ _ _ hn hT β o η σ
  obtain ⟨hS, _, _, rfl, rfl⟩ := hT
  exact ⟨ScreenLabelEnergy.invariant hn β o η σ,
    ScreenLabelEnergy.decomposition hn hS β o η σ⟩


end
end SigmaModel
