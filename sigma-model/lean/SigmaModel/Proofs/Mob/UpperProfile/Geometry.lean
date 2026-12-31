module

public import SigmaModel.Proofs.Mob.UpperProfile.Cutoff
public import SigmaModel.Proofs.Mob.UpperProfile.Laplacian
public import SigmaModel.Proofs.Mob.UpperProfile.WaveAlgebra
public import SigmaModel.Proofs.Mob.UpperProfile.Folding
public import SigmaModel.Statements.Spin.Variance
public import SigmaModel.Proofs.Spin.Means.Geometry

/-! Lifted boxes and zero extensions in L5651, L5658 and L5660. -/

public section

namespace SigmaModel.MobUpperProfile

open FiniteLaplacian

noncomputable section

/-- Lifted translated square, in the convention of SpinVariance. -/
@[expose] def planeBox (o : Lattice) (s : ℕ) : Finset Lattice :=
  (spinDescendants s 0 none).image (fun x => o + x)

theorem mem_planeBox {o x : Lattice} {s : ℕ} :
    x ∈ planeBox o s ↔ ∀ i, 0 ≤ (x - o) i ∧ (x - o) i < (s : ℤ) := by
  classical
  simp only [planeBox, spinDescendants, spinCellOffsets, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨y, ⟨v, rfl⟩, rfl⟩ i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, mul_zero, zero_add, add_sub_cancel_left]
    exact ⟨by positivity, by exact_mod_cast (v i).isLt⟩
  · intro h
    let v : Fin 2 → Fin s := fun i => ⟨((x - o) i).toNat, by
      exact_mod_cast (Int.toNat_lt (h i).1).mpr (h i).2⟩
    refine ⟨fun i => (v i : ℤ), ⟨v, by simp⟩, ?_⟩
    funext i
    change o i + (((x - o) i).toNat : ℤ) = x i
    rw [Int.toNat_of_nonneg (h i).1]
    simp [Pi.sub_apply]

theorem planeBox_card (o : Lattice) (s : ℕ) : (planeBox o s).card = s ^ 2 := by
  classical
  rw [planeBox, Finset.card_image_of_injective _ (add_right_injective o),
    SpinMeanProof.descendants_card]
  rfl

theorem proj_unitStep (R : ℕ) (i : Fin 2) :
    (Periods.square R R).proj (unitStep i) = step R R i := by
  fin_cases i <;> simp [Periods.square, unitStep, step]

private theorem offset_val {R s : ℕ} [NeZero R] (hs : s ≤ R) {o x : Lattice}
    (hx : x ∈ planeBox o s) (i : Fin 2) :
    (((((x - o) i : ℤ) : ZMod R).val : ℕ) : ℤ) = (x - o) i := by
  obtain ⟨h0, h1⟩ := mem_planeBox.mp hx i
  have h2 : (x - o) i < (R : ℤ) := h1.trans_le (by exact_mod_cast hs)
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 h2]

theorem proj_injOn_box {R s : ℕ} [NeZero R] (hs : s ≤ R) (o : Lattice) :
    Set.InjOn (Periods.square R R).proj (planeBox o s : Set Lattice) := by
  intro x hx y hy h
  have hh : (Periods.square R R).proj (x - o) =
      (Periods.square R R).proj (y - o) := by rw [map_sub, map_sub, h]
  have h0 := congrArg (fun z : Site R R => (z.1.val : ℤ)) hh
  have h1 := congrArg (fun z : Site R R => (z.2.val : ℤ)) hh
  change (((((x - o) 0 : ℤ) : ZMod R).val : ℕ) : ℤ) =
      (((((y - o) 0 : ℤ) : ZMod R).val : ℕ) : ℤ) at h0
  change (((((x - o) 1 : ℤ) : ZMod R).val : ℕ) : ℤ) =
      (((((y - o) 1 : ℤ) : ZMod R).val : ℕ) : ℤ) at h1
  rw [offset_val hs hx, offset_val hs hy] at h0 h1
  have hh' : x - o = y - o := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
  exact sub_left_injective hh'

theorem proj_box_image {R s : ℕ} (o : Lattice) :
    (planeBox o s).image (Periods.square R R).proj = square ((Periods.square R R).proj o) s := by
  classical
  ext y
  simp only [Finset.mem_image, square, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := mem_planeBox.mp hx
    refine ⟨((x - o) 0).toNat, ((x - o) 1).toNat, ⟨?_, ?_⟩, ?_⟩
    · exact_mod_cast (Int.toNat_lt (hx' 0).1).mpr (hx' 0).2
    · exact_mod_cast (Int.toNat_lt (hx' 1).1).mpr (hx' 1).2
    · change ((o 0 : ZMod R), (o 1 : ZMod R)) +
        ((((x - o) 0).toNat : ZMod R), (((x - o) 1).toNat : ZMod R)) = _
      apply Prod.ext
      · simp only [Prod.fst_add]
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (hx' 0).1]
        simp [Periods.square, Pi.sub_apply]
      · simp only [Prod.snd_add]
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (hx' 1).1]
        simp [Periods.square, Pi.sub_apply]
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
    refine ⟨o + ![(i : ℤ), (j : ℤ)], ?_, ?_⟩
    · rw [mem_planeBox, add_sub_cancel_left]
      intro k
      fin_cases k <;> simp <;> omega
    · rw [map_add]
      congr 1
      simp [Periods.square]

theorem planeCutoff_zero {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ) {r : ℝ}
    (hr : 1 ≤ r) {s : ℕ} {x : Lattice}
    (h : ∃ i, x i ≤ 1 ∨ (s : ℤ) - 2 ≤ x i) :
    planeCutoff ζ s r x = 0 := by
  have hr' : 0 < r := by linarith
  obtain ⟨i, hi⟩ := h
  rcases hi with hi | hi
  · have hz : ζ ((x i + 1 : ℝ) / r) = 0 :=
      hζ.2.2.1 _ ((div_le_iff₀ hr').mpr (by
        have : (x i : ℝ) ≤ 1 := by exact_mod_cast hi
        linarith))
    fin_cases i
    · change ζ ((x 0 + 1 : ℝ) / r) = 0 at hz
      simp [planeCutoff, hz]
    · change ζ ((x 1 + 1 : ℝ) / r) = 0 at hz
      simp [planeCutoff, hz]
  · have hz : ζ (((s : ℝ) - x i) / r) = 0 :=
      hζ.2.2.1 _ ((div_le_iff₀ hr').mpr (by
        have : (s : ℝ) - 2 ≤ x i := by exact_mod_cast hi
        linarith))
    fin_cases i
    · change ζ (((s : ℝ) - x 0) / r) = 0 at hz
      simp [planeCutoff, hz]
    · change ζ (((s : ℝ) - x 1) / r) = 0 at hz
      simp [planeCutoff, hz]

theorem planeCutoff_interior {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ) {s : ℕ}
    {r : ℝ} (hr : 1 ≤ r) {x : Lattice}
    (hx : ∀ i, 6 * r ≤ (x i : ℝ) + 1 ∧ 6 * r ≤ (s : ℝ) - x i) :
    planeCutoff ζ s r x = 1 := by
  have hr' : 0 < r := by linarith
  have hl (i : Fin 2) : ζ ((x i + 1 : ℝ) / r) = 1 :=
    hζ.2.2.2 _ ((le_div_iff₀ hr').mpr (hx i).1)
  have hu (i : Fin 2) : ζ (((s : ℝ) - x i) / r) = 1 :=
    hζ.2.2.2 _ ((le_div_iff₀ hr').mpr (hx i).2)
  simp [planeCutoff, hl, hu]

/-- The cutoff profile on the lifted square, with its phase at the projected site. -/
@[expose] def planeProfile {R : ℕ} [NeZero R] (ζ : ℝ → ℝ) (o : Lattice)
    (s : ℕ) (r : ℝ) (k : Site R R) (x : Lattice) : ℂ :=
  (planeCutoff ζ s r (x - o) : ℂ) * mobWaveProfile k s ((Periods.square R R).proj x)

theorem planeProfile_zero {R : ℕ} [NeZero R] {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ)
    {r : ℝ} (hr : 1 ≤ r) {s : ℕ} {o x : Lattice} (k : Site R R)
    (h : ∃ i, (x - o) i ≤ 1 ∨ (s : ℤ) - 2 ≤ (x - o) i) :
    planeProfile ζ o s r k x = 0 := by
  simp [planeProfile, planeCutoff_zero hζ hr h]

/-- The zero extension as a finitely supported array. -/
@[expose] def liftedProfile {R : ℕ} [NeZero R] {ζ : ℝ → ℝ}
    (hζ : IsMobWaveCutoff ζ) (o : Lattice) (s : ℕ) {r : ℝ} (hr : 1 ≤ r)
    (k : Site R R) : Lattice →₀ ℂ :=
  Finsupp.onFinset (planeBox o s) (planeProfile ζ o s r k) (by
    intro x hx
    by_contra hn
    rw [mem_planeBox] at hn
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    exact hx (planeProfile_zero hζ hr k ⟨i, by omega⟩))

@[simp] theorem liftedProfile_apply {R : ℕ} [NeZero R] {ζ : ℝ → ℝ}
    (hζ : IsMobWaveCutoff ζ) (o : Lattice) (s : ℕ) {r : ℝ} (hr : 1 ≤ r)
    (k : Site R R) (x : Lattice) :
    liftedProfile hζ o s hr k x = planeProfile ζ o s r k x := rfl

theorem unitStep_bound (i j : Fin 2) : -1 ≤ unitStep i j ∧ unitStep i j ≤ 1 := by
  simp only [unitStep, Pi.single_apply]
  split <;> decide

theorem liftedProfile_support {R : ℕ} [NeZero R] {ζ : ℝ → ℝ}
    (hζ : IsMobWaveCutoff ζ) (o : Lattice) (s : ℕ) {r : ℝ} (hr : 1 ≤ r)
    (k : Site R R) : (liftedProfile hζ o s hr k).support ⊆ planeBox o s := by
  intro x hx
  by_contra hn
  rw [mem_planeBox] at hn
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  exact (Finsupp.mem_support_iff.mp hx)
    (planeProfile_zero hζ hr k ⟨i, by omega⟩)

/-- The Laplacian vanishes on the boundary sites as well as outside the box. -/
theorem liftedLaplace_zero {R : ℕ} [NeZero R] {ζ : ℝ → ℝ}
    (hζ : IsMobWaveCutoff ζ) (o : Lattice) (s : ℕ) {r : ℝ} (hr : 1 ≤ r)
    (k : Site R R) {x : Lattice}
    (hx : ∃ i, (x - o) i ≤ 0 ∨ (s : ℤ) - 1 ≤ (x - o) i) :
    lap unitStep (liftedProfile hζ o s hr k) x = 0 := by
  obtain ⟨i, hi⟩ := hx
  have hz := planeProfile_zero hζ hr k (x := x) (o := o) (s := s) ⟨i, by omega⟩
  rw [lap_apply]
  apply Finset.sum_eq_zero
  intro j _
  simp only [liftedProfile_apply, hz, mul_zero, zero_sub]
  have hp : planeProfile ζ o s r k (x + unitStep j) = 0 :=
    planeProfile_zero hζ hr k ⟨i, by
      simp only [Pi.sub_apply, Pi.add_apply] at *
      have := unitStep_bound j i
      omega⟩
  have hm : planeProfile ζ o s r k (x - unitStep j) = 0 :=
    planeProfile_zero hζ hr k ⟨i, by
      simp only [Pi.sub_apply] at *
      have := unitStep_bound j i
      omega⟩
  rw [hp, hm]
  ring

theorem support_of_boundary_zero {f : Lattice →₀ ℂ} {o : Lattice} {s : ℕ}
    (hf : ∀ x, (∃ i, (x - o) i ≤ 0 ∨ (s : ℤ) - 1 ≤ (x - o) i) → f x = 0) :
    f.support ⊆ planeBox o s ∧
      ∀ i, (shift (unitStep i) f - f).support ⊆ planeBox o s := by
  constructor
  · intro x hx
    by_contra hn
    rw [mem_planeBox] at hn
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    exact Finsupp.mem_support_iff.mp hx (hf x ⟨i, by omega⟩)
  · intro i x hx
    by_contra hn
    rw [mem_planeBox] at hn
    push Not at hn
    obtain ⟨j, hj⟩ := hn
    have h1 := hf x ⟨j, by omega⟩
    have h2 := hf (x + unitStep i) ⟨j, by
      simp only [Pi.sub_apply, Pi.add_apply] at *
      have := unitStep_bound i j
      omega⟩
    exact Finsupp.mem_support_iff.mp hx (by simp [h1, h2])

theorem liftedProfile_fold {R : ℕ} [NeZero R] {ζ : ℝ → ℝ}
    (hζ : IsMobWaveCutoff ζ) (o : Lattice) {s : ℕ} (hs : s ≤ R) {r : ℝ} (hr : 1 ≤ r)
    (k : Site R R) :
    let p := (Periods.square R R).proj
    let a := p o
    ∀ x, Finsupp.mapDomain p (liftedProfile hζ o s hr k) x =
      (mobWaveCutoff ζ a s r x : ℂ) * mobWaveProfile k s x := by
  classical
  dsimp only
  let p := (Periods.square R R).proj
  let a := p o
  let f := liftedProfile hζ o s hr k
  intro x
  change Finsupp.mapDomain p f x = (mobWaveCutoff ζ a s r x : ℂ) * mobWaveProfile k s x
  by_cases hx : x ∈ square a s
  · rw [← proj_box_image (R := R) o] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [mapDomain_at p _ f (liftedProfile_support hζ o s hr k)
      (proj_injOn_box hs o) hy]
    change planeProfile ζ o s r k y = _
    have hmem : p y ∈ square a s := by
      rw [← proj_box_image o]
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    rw [planeProfile, mobWaveCutoff, ite_eq_left hmem]
    have h0 : (((p y - a).1.val : ℕ) : ℤ) = (y - o) 0 := by
      rw [← map_sub]
      exact offset_val hs hy 0
    have h1 : (((p y - a).2.val : ℕ) : ℤ) = (y - o) 1 := by
      rw [← map_sub]
      exact offset_val hs hy 1
    have h0' : ((p y - a).1.val : ℝ) = (y - o) 0 := by exact_mod_cast h0
    have h1' : ((p y - a).2.val : ℝ) = (y - o) 1 := by exact_mod_cast h1
    rw [h0', h1']
    congr 2
    simp only [planeCutoff]
    ring_nf
  · rw [mapDomain_outside p (planeBox o s) f (liftedProfile_support hζ o s hr k)
      (by rw [proj_box_image]; exact hx), mobWaveCutoff, ite_eq_right hx]
    simp

end

end SigmaModel.MobUpperProfile

