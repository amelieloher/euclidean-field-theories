module

public import Phi44.Proofs.S9.Pressure.Bond
import Mathlib.MeasureTheory.Integral.Pi

/-! # Exact tilings for the pressure comparison at paper line 2750 -/

public noncomputable section

open MeasureTheory

namespace Phi44.Proofs.Pressure

variable {k n : ℕ} [NeZero k] [NeZero n]

private def tileCoord (k n : ℕ) [NeZero k] [NeZero n] : ZMod k × ZMod n ≃ ZMod (k * n) :=
  ((Equiv.prodCongr (ZMod.finEquiv k).toEquiv.symm (ZMod.finEquiv n).toEquiv.symm).trans
    finProdFinEquiv).trans (ZMod.finEquiv (k * n)).toEquiv

private theorem finEquiv_val {m : ℕ} [NeZero m] (x : Fin m) :
    (ZMod.finEquiv m x).val = x.val := by
  cases m with
  | zero => exact Fin.elim0 x
  | succ m => rfl

private theorem tileCoord_eq_cast (x : ZMod k) (y : ZMod n) :
    tileCoord k n (x, y) = ((y.val + n * x.val : ℕ) : ZMod (k * n)) := by
  have h {m : ℕ} [NeZero m] (z : ZMod m) : ((ZMod.finEquiv m).symm z).val = z.val := by
    rw [← finEquiv_val, RingEquiv.apply_symm_apply]
  rw [← ZMod.natCast_zmod_val (tileCoord k n (x, y))]
  congr 1
  change (ZMod.finEquiv (k * n) (finProdFinEquiv
    ((ZMod.finEquiv k).symm x, (ZMod.finEquiv n).symm y))).val = _
  rw [finEquiv_val]
  change ((ZMod.finEquiv n).symm y).val + n * ((ZMod.finEquiv k).symm x).val = _
  rw [h, h]

private def tilesEquiv (k n : ℕ) [NeZero k] [NeZero n] :
    TorusSite k × TorusSite n ≃ TorusSite (k * n) :=
  (Equiv.arrowProdEquivProdArrow (Fin 4) (fun _ => ZMod k) (fun _ => ZMod n)).symm.trans
    (Equiv.piCongrRight fun _ => tileCoord k n)

private theorem tilesEquiv_apply (x : TorusSite k × TorusSite n) (i : Fin 4) :
    tilesEquiv k n x i = tileCoord k n (x.1 i, x.2 i) := rfl

/-- Bonds that stay inside the cube in the coordinate representatives of the torus. -/
@[expose] def cubeBonds (n : ℕ) [NeZero n] : Finset (TorusSite n × Fin 4) :=
  Finset.univ.filter fun b => (b.1 b.2).val + 1 < n

private theorem tileStep (x : TorusSite k) (y : TorusSite n) (i : Fin 4)
    (hy : (y i).val + 1 < n) :
    tilesEquiv k n (x, y + unitSite i) = tilesEquiv k n (x, y) + unitSite i := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [tilesEquiv_apply, Pi.add_apply, unitSite, Pi.single_eq_same]
    have hn : 1 < n := by omega
    have hval : (y i + 1).val = (y i).val + 1 := by
      let : Fact (1 < n) := ⟨hn⟩
      rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt hy]
    rw [tileCoord_eq_cast, tileCoord_eq_cast, hval]
    push_cast
    ring
  · simp [tilesEquiv_apply, Pi.add_apply, unitSite, Pi.single_eq_of_ne hj]

private def tileBondEquiv (k n : ℕ) [NeZero k] [NeZero n] :
    TorusSite k × (TorusSite n × Fin 4) ≃ TorusSite (k * n) × Fin 4 :=
  (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (tilesEquiv k n) (Equiv.refl _))

private def tileBonds (k n : ℕ) [NeZero k] [NeZero n] : Finset (TorusSite (k * n) × Fin 4) :=
  (Finset.univ ×ˢ cubeBonds n).map (tileBondEquiv k n).toEmbedding

private theorem volume_uncurry {B V : Type*} [Fintype B] [Fintype V] :
    MeasurePreserving (MeasurableEquiv.curry B V ℝ).symm volume volume := by
  let e := (MeasurableEquiv.curry B V ℝ).symm
  refine ⟨e.measurable, ?_⟩
  refine (Measure.pi_eq (μ := fun _ : B × V => (volume : Measure ℝ)) fun s _ => ?_).symm
  change (Measure.map e volume) (Set.univ.pi s) = _
  rw [e.map_apply]
  have he : e ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun x => Set.univ.pi (fun b => s (x, b))) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, MeasurableEquiv.coe_curry_symm, e,
      Function.uncurry_def, Prod.forall]
  rw [he, volume_pi_pi, Fintype.prod_prod_type]
  simp_rw [volume_pi_pi]

private theorem tiled_energy (g mass h : ℝ) (φ : TorusSite (k * n) → ℝ) :
    dataTorusEnergy (k * n) g (retain (k * n) mass h (tileBonds k n)) φ =
      ∑ b : TorusSite k, dataTorusEnergy n g (retain n mass h (cubeBonds n))
        (fun x => φ (tilesEquiv k n (b, x))) := by
  simp only [retain_energy, Finset.sum_sub_distrib]
  congr 1
  · rw [← Equiv.sum_comp (tilesEquiv k n) (fun x => onsite g mass h (φ x)),
      Fintype.sum_prod_type]
  · rw [tileBonds, Finset.sum_map, Finset.sum_product]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => ?_
    have ht := tileStep b a.1 a.2 ((Finset.mem_filter.mp ha).2)
    change φ (tilesEquiv k n (b, a.1)) * φ (tilesEquiv k n (b, a.1) + unitSite a.2) = _
    rw [← ht]

private theorem tiled_partition (g mass h : ℝ) :
    (∫ φ, Real.exp (-dataTorusEnergy (k * n) g (retain (k * n) mass h (tileBonds k n)) φ)) =
    (∫ φ, Real.exp (-dataTorusEnergy n g (retain n mass h (cubeBonds n)) φ)) ^
      Fintype.card (TorusSite k) := by
  let E := dataTorusEnergy (k * n) g (retain (k * n) mass h (tileBonds k n))
  let e := MeasurableEquiv.piCongrLeft (fun _ : TorusSite (k * n) => ℝ) (tilesEquiv k n)
  change (∫ φ, Real.exp (-E φ)) = _
  rw [← (volume_measurePreserving_piCongrLeft (fun _ : TorusSite (k * n) => ℝ)
    (tilesEquiv k n)).integral_comp' (fun φ => Real.exp (-E φ))]
  change (∫ φ, Real.exp (-E (e φ))) = _
  rw [← (volume_uncurry (B := TorusSite k) (V := TorusSite n)).integral_comp'
    (fun φ => Real.exp (-E (e φ)))]
  simp only [e, E, tiled_energy, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast, MeasurableEquiv.coe_curry_symm,
    Function.uncurry_def, Equiv.symm_apply_apply, cast_eq, ← Finset.sum_neg_distrib, Real.exp_sum]
  exact integral_fintype_prod_volume_eq_pow (ι := TorusSite k)
    (fun φ : TorusField n => Real.exp (-dataTorusEnergy n g (retain n mass h (cubeBonds n)) φ))

private theorem torus_card (n : ℕ) [NeZero n] : Fintype.card (TorusSite n) = n ^ 4 := by
  simp [TorusSite, ZMod.card]

private theorem face_card (i : Fin 4) :
    (Finset.univ.filter fun x : TorusSite n => (x i).val + 1 ≥ n).card = n ^ 3 := by
  let z : ZMod n := ((n - 1 : ℕ) : ZMod n)
  have hz : z.val = n - 1 := ZMod.val_natCast_of_lt (by have := NeZero.pos n; omega)
  have hp (x : TorusSite n) : (x i).val + 1 ≥ n ↔ x i = z := by
    have := ZMod.val_lt (x i)
    rw [← (ZMod.val_injective n).eq_iff, hz]
    omega
  simp_rw [hp]
  have hh := Fintype.card_filter_piFinset_const_eq_of_mem
    (Finset.univ : Finset (ZMod n)) i (Finset.mem_univ z)
  simpa [ZMod.card] using hh

private theorem cube_missing :
    (Finset.univ \ cubeBonds n).card = 4 * n ^ 3 := by
  classical
  have he : Finset.univ \ cubeBonds n =
      Finset.univ.filter fun b : TorusSite n × Fin 4 => (b.1 b.2).val + 1 ≥ n := by
    ext b
    simp [cubeBonds]
  rw [he, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, face_card]
  simp

private theorem tile_missing :
    (Finset.univ \ tileBonds k n).card = k ^ 4 * (4 * n ^ 3) := by
  classical
  have he : Finset.univ \ tileBonds k n =
      (Finset.univ ×ˢ (Finset.univ \ cubeBonds n)).map (tileBondEquiv k n).toEmbedding := by
    ext b
    obtain ⟨a, rfl⟩ := (tileBondEquiv k n).surjective b
    simp [tileBonds]
  rw [he, Finset.card_map, Finset.card_product, Finset.card_univ, torus_card, cube_missing]

/-- Pressure of the cube with the wrap bonds removed. -/
@[expose] def cutCubePressure (n : ℕ) [NeZero n] (g mass h : ℝ) : ℝ :=
  cutLog n g mass h (cubeBonds n) / (n : ℝ) ^ 4

private theorem full_log (n : ℕ) [NeZero n] (g mass h : ℝ) :
    cutLog n g mass h Finset.univ = Real.log (torusPartition n mass g h) := by
  have he : retain n mass h Finset.univ = SiteData.uniform mass h := by
    simp [retain, SiteData.uniform]
  simp only [cutLog, he, dataTorusEnergy_uniform, torusPartition]

/-- Cutting the wrap bonds of one torus or of its exact tiling costs at most four faces per cube. -/
theorem torus_cut_estimates (h1 : GibbsMoments.Stmt) (g mass h : ℝ) (hg : 0 < g) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ (n : ℕ) [NeZero n], |torusPressure n mass g h - cutCubePressure n g mass h| ≤ B / n) ∧
      (∀ (k n : ℕ) [NeZero k] [NeZero n],
        |torusPressure (k * n) mass g h - cutCubePressure n g mass h| ≤ B / n) := by
  classical
  obtain ⟨K, hK, hcost⟩ := exists_cut_cost h1 g mass h hg
  have hc (N : ℕ) [NeZero N] (s : Finset (TorusSite N × Fin 4)) :
      |torusPressure N mass g h - cutLog N g mass h s / (N : ℝ) ^ 4| ≤
        K * (Finset.univ \ s).card / (N : ℝ) ^ 4 := by
    have he : s ∪ (Finset.univ \ s) = Finset.univ := by ext b; simp
    have hi := hcost N s (Finset.univ \ s)
    rw [he, full_log] at hi
    rw [torusPressure, ← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) ^ 4)]
    exact div_le_div_of_nonneg_right hi (by positivity)
  refine ⟨4 * K, by positivity, ?_, ?_⟩
  · intro n _
    have hi := hc n (cubeBonds n)
    rw [cube_missing] at hi
    push_cast at hi
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    change |torusPressure n mass g h - cutLog n g mass h (cubeBonds n) / (n : ℝ) ^ 4| ≤ _
    convert hi using 1
    field_simp
  · intro k n _ _
    have hi := hc (k * n) (tileBonds k n)
    rw [tile_missing] at hi
    have he : cutLog (k * n) g mass h (tileBonds k n) / ((k * n : ℕ) : ℝ) ^ 4 =
        cutCubePressure n g mass h := by
      unfold cutCubePressure cutLog
      rw [tiled_partition, Real.log_pow, torus_card]
      push_cast
      have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
      have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      field_simp
    rw [he] at hi
    push_cast at hi
    have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    convert hi using 1
    field_simp

end Phi44.Proofs.Pressure
