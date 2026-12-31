module

public import KPZ.Proofs.Sec05.ContactSquare.Coordinates
public import KPZ.Statements.Sec05.Basic
import KPZ.Proofs.Sec05.ContactSquare.TorusCell
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Common.Cell

/-!
# Changing the two pairs in the torus integral

The two center/difference changes of variables in Step 2 of the proof of Proposition 5.13
preserve the integral of a bounded periodic test on the configuration cell.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.ContactSquare

private abbrev Pair := Plane × Plane
private abbrev Block (m : ℕ) := Pair × Pair × (Fin m → Plane)

private noncomputable def centerToPositions (q : Pair) : Pair :=
  (q.1 + (1 / 2 : ℝ) • q.2, q.1 - (1 / 2 : ℝ) • q.2)

private theorem measurable_centerToPositions : Measurable centerToPositions := by
  unfold centerToPositions
  fun_prop

private theorem pair_transform_integral {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) {f : Pair → ℝ} (hf : Measurable f)
    (h₁ : ∀ b ∈ lattice l, ∀ x y, f (x + b, y) = f (x, y))
    (h₂ : ∀ b ∈ lattice l, ∀ x y, f (x, y + b) = f (x, y))
    {M : ℝ} (hM : ∀ p, |f p| ≤ M) :
    let ν := (volume : Measure Plane).restrict (cell l)
    (∫ p, f p ∂ν.prod ν) = ∫ p, f (centerToPositions p) ∂ν.prod ν := by
  intro ν
  have hc : volume (cell l) < ⊤ := (measure_mono
    (KPZ.cell_subset_ball hl hlt)).trans_lt (isCompact_closedBall _ _).measure_lt_top
  let : IsFiniteMeasure ν := ⟨by simpa only [ν, Measure.restrict_apply_univ] using hc⟩
  have hi : Integrable f (ν.prod ν) :=
    .of_bound hf.aestronglyMeasurable M (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using hM p)
  have hi' : Integrable (fun p => f (centerToPositions p)) (ν.prod ν) :=
    .of_bound (hf.comp measurable_centerToPositions).aestronglyMeasurable M
      (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using hM (centerToPositions p))
  rw [integral_prod_symm _ hi, integral_prod_symm _ hi']
  exact integral_cell_center_difference hl hlt hf h₁ h₂ hM

private theorem pair_blocks_transform {m : ℕ} {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) {f : Block m → ℝ} (hf : Measurable f)
    (h₁ : ∀ b ∈ lattice l, ∀ x y c d u, f ((x + b, y), (c, d), u) = f ((x, y), (c, d), u))
    (h₂ : ∀ b ∈ lattice l, ∀ x y c d u, f ((x, y + b), (c, d), u) = f ((x, y), (c, d), u))
    (h₃ : ∀ b ∈ lattice l, ∀ x y c d u, f ((x, y), (c + b, d), u) = f ((x, y), (c, d), u))
    (h₄ : ∀ b ∈ lattice l, ∀ x y c d u, f ((x, y), (c, d + b), u) = f ((x, y), (c, d), u))
    {M : ℝ} (hM : ∀ p, |f p| ≤ M) :
    let ν := (volume : Measure Plane).restrict (cell l)
    let L := (ν.prod ν).prod ((ν.prod ν).prod (Measure.pi fun _ : Fin m => ν))
    (∫ p, f p ∂L) = ∫ p, f (centerToPositions p.1, centerToPositions p.2.1, p.2.2) ∂L := by
  intro ν L
  have hc : volume (cell l) < ⊤ := (measure_mono
    (KPZ.cell_subset_ball hl hlt)).trans_lt (isCompact_closedBall _ _).measure_lt_top
  let : IsFiniteMeasure ν := ⟨by simpa only [ν, Measure.restrict_apply_univ] using hc⟩
  let μ := ν.prod ν
  let U := Measure.pi fun _ : Fin m => ν
  have hI {α : Type} [MeasurableSpace α] (v : Measure α) [IsFiniteMeasure v]
      (g : α → Block m) (hg : Measurable g) : Integrable (fun p => f (g p)) v :=
    .of_bound (hf.comp hg).aestronglyMeasurable M
      (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using hM (g p))
  let F (p : Block m) := f (centerToPositions p.1, p.2)
  let G (p : Block m) := f (centerToPositions p.1, centerToPositions p.2.1, p.2.2)
  have hF : Measurable (fun p : Block m => (centerToPositions p.1, p.2)) :=
    (measurable_centerToPositions.comp measurable_fst).prodMk measurable_snd
  have hG : Measurable (fun p : Block m => (centerToPositions p.1, centerToPositions p.2.1, p.2.2)) :=
    (measurable_centerToPositions.comp measurable_fst).prodMk
      ((measurable_centerToPositions.comp measurable_snd.fst).prodMk measurable_snd.snd)
  calc
    _ = ∫ p, F p ∂L := by
      change (∫ p, f p ∂μ.prod (μ.prod U)) = ∫ p, F p ∂μ.prod (μ.prod U)
      have hi : Integrable f (μ.prod (μ.prod U)) := hI _ id measurable_id
      have hiF : Integrable F (μ.prod (μ.prod U)) := hI _ _ hF
      rw [integral_prod_symm _ hi, integral_prod_symm _ hiF]
      congr 1 with q
      exact pair_transform_integral hl hlt (hf.comp (measurable_id.prodMk measurable_const))
        (fun b hb x y => h₁ b hb x y q.1.1 q.1.2 q.2)
        (fun b hb x y => h₂ b hb x y q.1.1 q.1.2 q.2) (fun p => hM (p, q))
    _ = _ := by
      change (∫ p, F p ∂μ.prod (μ.prod U)) = ∫ p, G p ∂μ.prod (μ.prod U)
      have hiF : Integrable F (μ.prod (μ.prod U)) := hI _ _ hF
      have hiG : Integrable G (μ.prod (μ.prod U)) := hI _ _ hG
      rw [integral_prod _ hiF, integral_prod _ hiG]
      congr 1 with p
      have hp : Measurable (fun q : Pair × (Fin m → Plane) =>
          (centerToPositions p, q) : _ → Block m) := measurable_const.prodMk measurable_id
      have hp' : Measurable (fun q : Pair × (Fin m → Plane) =>
          (centerToPositions p, centerToPositions q.1, q.2) : _ → Block m) :=
        measurable_const.prodMk ((measurable_centerToPositions.comp measurable_fst).prodMk
          measurable_snd)
      rw [integral_prod_symm _ (hI _ _ hp), integral_prod_symm _ (hI _ _ hp')]
      congr 1 with u
      exact pair_transform_integral hl hlt (hf.comp (measurable_const.prodMk
        (measurable_id.prodMk measurable_const)))
        (fun b hb c d => h₃ b hb _ _ c d u) (fun b hb c d => h₄ b hb _ _ c d u)
        (fun q => hM (centerToPositions p, q, u))

private noncomputable def blocksEquiv {m : ℕ} {ι : Type} (e : ContactLabels m ≃ ι) :
    Block m ≃ᵐ (ι → Plane) :=
  let v : Pair ≃ᵐ (Fin 2 → Plane) := MeasurableEquiv.finTwoArrow.symm
  let w := Equiv.swap (.inl 1 : ContactLabels m) (.inr (.inl 0))
  (v.prodCongr (v.prodCongr (MeasurableEquiv.refl _))).trans
    (((MeasurableEquiv.refl _).prodCongr
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin m => Plane)).symm)).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : ContactLabels m => Plane)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : ι => Plane) (w.trans e))))

private theorem blocksEquiv_measurePreserving {m : ℕ} {ι : Type} (e : ContactLabels m ≃ ι)
    [Fintype ι] (ν : Measure Plane) [SigmaFinite ν] :
    MeasurePreserving (blocksEquiv e)
      ((ν.prod ν).prod ((ν.prod ν).prod (Measure.pi fun _ : Fin m => ν)))
      (Measure.pi fun _ : ι => ν) := by
  have h₁ := (measurePreserving_finTwoArrow ν).symm
  have h₂ := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : Fin 2 ⊕ Fin m => Plane)
    (fun _ => ν)
  have h₃ := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : ContactLabels m => Plane)
    (fun _ => ν)
  have h₄ := measurePreserving_piCongrLeft (fun _ : ι => ν)
    ((Equiv.swap (.inl 1 : ContactLabels m) (.inr (.inl 0))).trans e)
  exact (h₄.comp h₃).comp (((MeasurePreserving.id _).prod h₂).comp
    (h₁.prod (h₁.prod (MeasurePreserving.id _))))

private theorem blocksEquiv_left {m : ℕ} {ι : Type} (e : ContactLabels m ≃ ι) (p : Block m)
    (j : Fin 2) :
    blocksEquiv e p (e (.inl j)) = ![p.1.1, p.2.1.1] j := by
  fin_cases j <;> simp [blocksEquiv, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast, Equiv.swap_apply_of_ne_of_ne,
    MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.sumPiEquivProdPi,
    MeasurableEquiv.prodCongr, MeasurableEquiv.refl, MeasurableEquiv.finTwoArrow,
    MeasurableEquiv.piFinTwo, piFinTwoEquiv]

private theorem blocksEquiv_right {m : ℕ} {ι : Type} (e : ContactLabels m ≃ ι) (p : Block m)
    (j : Fin 2) :
    blocksEquiv e p (e (.inr (.inl j))) = ![p.1.2, p.2.1.2] j := by
  fin_cases j <;> simp [blocksEquiv, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast, Equiv.swap_apply_of_ne_of_ne,
    MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.sumPiEquivProdPi,
    MeasurableEquiv.prodCongr, MeasurableEquiv.refl, MeasurableEquiv.finTwoArrow,
    MeasurableEquiv.piFinTwo, piFinTwoEquiv]

private theorem blocksEquiv_other {m : ℕ} {ι : Type} (e : ContactLabels m ≃ ι) (p : Block m)
    (j : Fin m) : blocksEquiv e p (e (.inr (.inr j))) = p.2.2 j := by
  simp [blocksEquiv, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast, Equiv.swap_apply_of_ne_of_ne,
    MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.sumPiEquivProdPi,
    MeasurableEquiv.prodCongr, MeasurableEquiv.refl, MeasurableEquiv.finTwoArrow,
    MeasurableEquiv.piFinTwo, piFinTwoEquiv]

private theorem blocksEquiv_add {m : ℕ} {ι : Type} (e : ContactLabels m ≃ ι) (p q : Block m) :
    blocksEquiv e (p + q) = blocksEquiv e p + blocksEquiv e q := by
  funext i
  obtain ⟨i, rfl⟩ := e.surjective i
  rcases i with j | (j | j)
  · fin_cases j <;> simp [blocksEquiv_left]
  · fin_cases j <;> simp [blocksEquiv_right]
  · simp [blocksEquiv_other]

private theorem blocksEquiv_lattice {m : ℕ} {ι : Type} (e : ContactLabels m ≃ ι) (l : ℝ≥0∞)
    (p : Block m) (h₁ : p.1.1 ∈ lattice l) (h₂ : p.1.2 ∈ lattice l)
    (h₃ : p.2.1.1 ∈ lattice l) (h₄ : p.2.1.2 ∈ lattice l)
    (h₅ : ∀ j, p.2.2 j ∈ lattice l) (i : ι) :
    blocksEquiv e p i ∈ lattice l := by
  obtain ⟨i, rfl⟩ := e.surjective i
  rcases i with j | (j | j)
  · rw [blocksEquiv_left]
    fin_cases j
    · exact h₁
    · exact h₃
  · rw [blocksEquiv_right]
    fin_cases j
    · exact h₂
    · exact h₄
  · rw [blocksEquiv_other]
    exact h₅ j

/-- The centers packed into the center coordinates of the cylinder. -/
private def packCenters {m : ℕ} (p₀ p₁ : Plane) (u : Fin m → Plane) :
    Fin (2 + m) → Plane :=
  fun i => match finSumFinEquiv.symm i with
  | .inl j => ![p₀, p₁] j
  | .inr j => u j

private theorem blocksEquiv_center {m n : ℕ} (e : ContactLabels m ≃ Fin n) (p : Block m) :
    blocksEquiv e (centerToPositions p.1, centerToPositions p.2.1, p.2.2) =
      contactPositions e (packCenters p.1.1 p.2.1.1 p.2.2) ![p.1.2, p.2.1.2] := by
  funext i
  obtain ⟨i, rfl⟩ := e.surjective i
  rcases i with j | (j | j)
  · fin_cases j <;>
      simp [blocksEquiv_left, contactPositions, packCenters, centerToPositions]
  · fin_cases j <;>
      simp [blocksEquiv_right, contactPositions, packCenters, centerToPositions]
  · simp [blocksEquiv_other, contactPositions, packCenters]

/-- Perform both changes of variables on the configuration integral. Each pair in the
result consists of a center and a difference, with both integrated over the cell. -/
private theorem integral_two_contact_blocks {m n : ℕ} (e : ContactLabels m ≃ Fin n)
    {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {f : (Fin n → Plane) → ℝ}
    (hf : Measurable f) (hper : IsPeriodicTest l f) {M : ℝ}
    (hM : ∀ X, |f X| ≤ M) :
    let ν := (volume : Measure Plane).restrict (cell l)
    let L := (ν.prod ν).prod ((ν.prod ν).prod (Measure.pi fun _ : Fin m => ν))
    (∫ X in cellPi l n, f X) = ∫ p, f
      (contactPositions e (packCenters p.1.1 p.2.1.1 p.2.2) ![p.1.2, p.2.1.2]) ∂L := by
  intro ν L
  rw [cellPi, volume_pi, Measure.restrict_pi_pi]
  rw [← (blocksEquiv_measurePreserving e ν).integral_comp (blocksEquiv e).measurableEmbedding f]
  simp_rw [← blocksEquiv_center]
  let g (p : Block m) := f (blocksEquiv e p)
  change (∫ p, g p ∂L) = ∫ p, g (centerToPositions p.1, centerToPositions p.2.1, p.2.2) ∂L
  have H (p q : Block m) (h₁ : q.1.1 ∈ lattice l) (h₂ : q.1.2 ∈ lattice l)
      (h₃ : q.2.1.1 ∈ lattice l) (h₄ : q.2.1.2 ∈ lattice l)
      (h₅ : ∀ j, q.2.2 j ∈ lattice l) : g (p + q) = g p := by
    unfold g
    rw [blocksEquiv_add]
    exact hper _ (blocksEquiv_lattice e l q h₁ h₂ h₃ h₄ h₅) _
  have h0 := WeightAux.zero_mem_lattice l
  refine pair_blocks_transform hl hlt (hf.comp (blocksEquiv e).measurable) ?_ ?_ ?_ ?_
    (fun p => hM _)
  · intro b hb x y c d u
    simpa only [Prod.mk_add_mk, add_zero] using
      H ((x, y), (c, d), u) ((b, 0), (0, 0), 0) hb h0 h0 h0 (fun _ => h0)
  · intro b hb x y c d u
    simpa only [Prod.mk_add_mk, add_zero] using
      H ((x, y), (c, d), u) ((0, b), (0, 0), 0) h0 hb h0 h0 (fun _ => h0)
  · intro b hb x y c d u
    simpa only [Prod.mk_add_mk, add_zero] using
      H ((x, y), (c, d), u) ((0, 0), (b, 0), 0) h0 h0 hb h0 (fun _ => h0)
  · intro b hb x y c d u
    simpa only [Prod.mk_add_mk, add_zero] using
      H ((x, y), (c, d), u) ((0, 0), (0, b), 0) h0 h0 h0 hb (fun _ => h0)

private def centerIndexEquiv (m : ℕ) : ContactLabels m ≃ Fin (2 + m) ⊕ Fin 2 where
  toFun p := match p with
    | .inl j => .inl (Fin.castAdd m j)
    | .inr (.inl j) => .inr j
    | .inr (.inr j) => .inl (Fin.natAdd 2 j)
  invFun p := match p with
    | .inl j => match finSumFinEquiv.symm j with
      | .inl j => .inl j
      | .inr j => .inr (.inr j)
    | .inr j => .inr (.inl j)
  left_inv p := by
    rcases p with j | (j | j) <;> simp
  right_inv p := by
    rcases p with j | j
    · obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
      cases j <;> simp
    · rfl

private noncomputable def centerBlocksEquiv (m : ℕ) :
    Block m ≃ᵐ (Fin (2 + m) → Plane) × (Fin 2 → Plane) :=
  (blocksEquiv (centerIndexEquiv m)).trans (MeasurableEquiv.sumPiEquivProdPi (fun _ => Plane))

private theorem centerBlocksEquiv_apply (m : ℕ) (p : Block m) :
    centerBlocksEquiv m p = (packCenters p.1.1 p.2.1.1 p.2.2, ![p.1.2, p.2.1.2]) := by
  let e := centerIndexEquiv m
  have q₁ (j : Fin (2 + m)) : (centerBlocksEquiv m p).1 j = packCenters p.1.1 p.2.1.1 p.2.2 j := by
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    cases j with
    | inl j =>
      change blocksEquiv e p (e (.inl j)) = _
      rw [blocksEquiv_left]
      simp only [packCenters, Equiv.symm_apply_apply]
    | inr j =>
      change blocksEquiv e p (e (.inr (.inr j))) = _
      rw [blocksEquiv_other]
      simp only [packCenters, Equiv.symm_apply_apply]
  have q₂ (j : Fin 2) : (centerBlocksEquiv m p).2 j = ![p.1.2, p.2.1.2] j := by
    change blocksEquiv e p (e (.inr (.inl j))) = _
    rw [blocksEquiv_right]
  exact Prod.ext (funext q₁) (funext q₂)

/-- Product cell measure is preserved by taking both contact centers and both short lifts.
The order of integration on the right is centers, then differences. -/
public theorem integral_two_contact_coordinates {m n : ℕ} (e : ContactLabels m ≃ Fin n)
    {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {f : (Fin n → Plane) → ℝ}
    (hf : Measurable f) (hper : IsPeriodicTest l f) {M : ℝ}
    (hM : ∀ X, |f X| ≤ M) :
    (∫ X in cellPi l n, f X) =
      ∫ y in cellPi l (2 + m), ∫ z in cellPi l 2, f (contactPositions e y z) := by
  let ν := (volume : Measure Plane).restrict (cell l)
  have hc : volume (cell l) < ⊤ := (measure_mono
    (KPZ.cell_subset_ball hl hlt)).trans_lt (isCompact_closedBall _ _).measure_lt_top
  let : IsFiniteMeasure ν := ⟨by simpa only [ν, Measure.restrict_apply_univ] using hc⟩
  let μ := Measure.pi fun _ : Fin (2 + m) => ν
  let ρ := Measure.pi fun _ : Fin 2 => ν
  let L := (ν.prod ν).prod ((ν.prod ν).prod (Measure.pi fun _ : Fin m => ν))
  let F (p : (Fin (2 + m) → Plane) × (Fin 2 → Plane)) := f (contactPositions e p.1 p.2)
  have hmp : MeasurePreserving (centerBlocksEquiv m) L (μ.prod ρ) :=
    (measurePreserving_sumPiEquivProdPi (fun _ => ν)).comp
      (blocksEquiv_measurePreserving (centerIndexEquiv m) ν)
  have hF : Integrable F (μ.prod ρ) :=
    .of_bound (hf.comp ((contactPositions_contDiff e (k := 0)).continuous.measurable)).aestronglyMeasurable
      M (ae_of_all _ fun p => by simp only [F, Real.norm_eq_abs]; exact hM _)
  have h := integral_two_contact_blocks e hl hlt hf hper hM
  change _ = ∫ p, F (packCenters p.1.1 p.2.1.1 p.2.2, ![p.1.2, p.2.1.2]) ∂L at h
  simp_rw [← centerBlocksEquiv_apply] at h
  rw [h, hmp.integral_comp (centerBlocksEquiv m).measurableEmbedding F, integral_prod _ hF]
  simp only [μ, ρ, cellPi, volume_pi, Measure.restrict_pi_pi]
  rfl

end KPZ.ContactSquare
