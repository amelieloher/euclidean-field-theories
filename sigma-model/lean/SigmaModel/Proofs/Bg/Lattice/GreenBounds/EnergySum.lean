module

public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.EnergyExpansion
public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.LatticePowerSums
public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.RadialLogSum

/-!
# Summation of the energy-square asymptotic

L2606–L2610 combine the inner disk expansion, the origin, and the torus and
plane tails. The radial inverse-square sum supplies the logarithm.
-/

public section

namespace SigmaModel.Bg.GreenBounds

@[expose] noncomputable def planeEnergySquare (x : Lattice) : ℝ :=
  greenEnergy id planeGreen x ^ 2

@[expose] noncomputable def torusEnergySquare (s : ℕ) [NeZero s] (x : Site s s) : ℝ :=
  greenEnergy (reduceSite s s) (torusGreen : Site s s → ℝ) x ^ 2

private theorem planeEnergySquare_nonneg (x : Lattice) : 0 ≤ planeEnergySquare x := sq_nonneg _

private theorem torusEnergySquare_nonneg (s : ℕ) [NeZero s] (x : Site s s) :
    0 ≤ torusEnergySquare s x := sq_nonneg _

private theorem square_energy_majorant {I : Type*} [Fintype I] (hcard : Fintype.card I = 4)
    (f : I → ℝ) (B r : ℝ) (h : ∀ u, |f u| ≤ B / (1 + r)) :
    (∑ u, f u ^ 2) ^ 2 ≤ 16 * B ^ 4 / (1 + r) ^ 4 := by
  have h₁ : (∑ u, f u ^ 2) ≤ 4 * (B / (1 + r)) ^ 2 := by
    calc
      _ ≤ ∑ _ : I, (B / (1 + r)) ^ 2 := by
        apply Finset.sum_le_sum
        intro u _
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h u) 2
      _ = _ := by simp [hcard]
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) h₁ 2).trans_eq ?_
  rw [mul_pow, ← pow_mul, div_pow]
  ring

private theorem energy_square_decay :
    ∃ B : ℝ, 0 < B ∧
      (∀ x, planeEnergySquare x ≤ B / (1 + latticeRadius x) ^ 4) ∧
      ∀ (s : ℕ) [NeZero s], 3 ≤ s → ∀ x : Site s s,
        torusEnergySquare s x ≤ B / (1 + latticeRadius (centeredSite x)) ^ 4 := by
  obtain ⟨C, hC, h⟩ := GreenDifferenceBounds.proof.2 1 (by decide)
  refine ⟨16 * C ^ 4, by positivity, ?_, ?_⟩
  · intro x
    have hp (u : Fin 2 × Bool) := (h [u] rfl).1 x
    simpa only [greenDiff, pow_one, planeEnergySquare, greenEnergy, id_eq] using
      square_energy_majorant (by decide) (fun u : Fin 2 × Bool => greenDiff [u] planeGreen x)
        C (latticeRadius x)
        (fun u => by simpa only [pow_one] using hp u)
  · intro s _ hs x
    let z := centeredSite x
    let gs (y : Lattice) := torusGreen (reduceSite s s y)
    have ht (u : Fin 2 × Bool) := ((h [u] rfl).2 s hs x).1
    have hE : torusEnergySquare s x = (∑ u : Fin 2 × Bool, (greenDiff [u] gs z) ^ 2) ^ 2 := by
      simp only [torusEnergySquare, greenEnergy, greenDiff, gs, map_add, z, reduce_centeredSite]
    rw [hE]
    exact square_energy_majorant (by decide) _ C (latticeRadius z)
      (fun u => by simpa only [pow_one] using ht u)

private theorem origin_energy_error (s : ℕ) [NeZero s] :
    |torusEnergySquare s 0 - planeEnergySquare 0| ≤ 1 / (s : ℝ) ^ 2 := by
  have hs₀ : 0 < (s : ℝ) := by exact_mod_cast NeZero.pos s
  have hs₁ : 1 ≤ (s : ℝ) := by exact_mod_cast NeZero.pos s
  let t : ℝ := 1 - ((s : ℝ) ^ 2)⁻¹
  have hI : ((s : ℝ) ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have ht₀ : 0 ≤ t := sub_nonneg.mpr hI
  have ht₁ : t ≤ 1 := sub_le_self _ (by positivity)
  have hP₀ : planeEnergySquare 0 = 1 / 16 := by
    unfold planeEnergySquare greenEnergy
    simp only [zero_add, id_eq, planeGreen_at_signedStep]
    norm_num
  have hP : torusEnergySquare s 0 = t ^ 4 / 16 := by
    unfold torusEnergySquare greenEnergy
    simp only [zero_add, torusGreen_at_signedStep, Finset.sum_const, nsmul_eq_mul]
    norm_num
    dsimp [t]
    ring
  rw [hP₀, hP, ← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
  have h := abs_pow_sub_pow_le t 1 4
  rw [abs_of_nonneg ht₀, abs_one, max_eq_right ht₁] at h
  norm_num at h
  have he : |t - 1| = ((s : ℝ) ^ 2)⁻¹ := by
    unfold t
    rw [show 1 - ((s : ℝ) ^ 2)⁻¹ - 1 = -((s : ℝ) ^ 2)⁻¹ by ring, abs_neg,
      abs_of_nonneg (by positivity)]
  rw [he] at h
  refine (div_le_div_of_nonneg_right h (by norm_num)).trans ?_
  simp only [one_div]
  have hp : 0 ≤ ((s : ℝ) ^ 2)⁻¹ := by positivity
  linarith only [hp]

private def centeredEmbedding (s : ℕ) [NeZero s] : Site s s ↪ Lattice :=
  ⟨centeredSite, fun {x y} h => by
    simpa only [reduce_centeredSite] using congrArg (reduceSite s s) h⟩

private theorem sum_centered (s : ℕ) [NeZero s] (S : Finset (Site s s)) (f : Lattice → ℝ) :
    (∑ x ∈ S, f (centeredSite x)) = ∑ z ∈ S.map (centeredEmbedding s), f z := by
  rw [Finset.sum_map]
  rfl

private theorem finite_tail_sum (s : ℕ) [NeZero s] (S : Finset Lattice)
    (hS : ∀ x ∈ S, (s : ℝ) / 4 < latticeRadius x) :
    (∑ x ∈ S, 1 / (1 + latticeRadius x) ^ 4) ≤ 1024 / (s : ℝ) ^ 2 := by
  let e (x : ↑S) : {y : Lattice // (s : ℝ) / 4 < latticeRadius y} := ⟨x.1, hS _ x.2⟩
  let w (x : Lattice) := 1 / (1 + latticeRadius x) ^ 4
  have he : Function.Injective e := fun x y h =>
    Subtype.ext (congrArg (fun z : {y : Lattice // (s : ℝ) / 4 < latticeRadius y} => z.1) h)
  have hw : ∀ x, 0 ≤ w x := fun x => by
    have := latticeRadius_nonneg x
    dsimp [w]
    positivity
  have hs := summable_inverse_radius (m := 4) (by decide)
  have h := Summable.tsum_le_tsum_of_inj e he (fun x _ => hw x.1) (fun x => le_refl (w x.1))
    Summable.of_finite (hs.subtype _)
  rw [tsum_fintype] at h
  have hEq : (∑ x : ↑S, w x.1) = ∑ x ∈ S, w x := Finset.sum_attach S w
  rw [hEq] at h
  exact h.trans (inverse_radius_four_tail s)

private theorem inner_error_weight_sum (s : ℕ) [NeZero s] :
    let r (x : Site s s) := latticeRadius (centeredSite x)
    (∑ x ∈ innerGreenSites s,
      (1 / ((s : ℝ) ^ 2 * r x ^ 3) + 1 / ((s : ℝ) ^ 3 * r x) + 1 / (s : ℝ) ^ 4)) ≤
      (8 * (∑' x : Lattice, 1 / (1 + latticeRadius x) ^ 3) + 33) / (s : ℝ) ^ 2 := by
  classical
  intro r
  let I := innerGreenSites s
  let w (x : Lattice) := 1 / (1 + latticeRadius x) ^ 3
  let W := ∑' x, w x
  have hs₀ : 0 < (s : ℝ) := by exact_mod_cast NeZero.pos s
  have hs₁ : 1 ≤ (s : ℝ) := by exact_mod_cast NeZero.pos s
  have hr (x : Site s s) (hx : x ∈ I) : 1 ≤ r x := (Finset.mem_filter.mp hx).2.1
  have hw (x : Lattice) : 0 ≤ w x := by
    have := latticeRadius_nonneg x
    dsimp [w]
    positivity
  have hsum3 : (∑ x ∈ I, 1 / r x ^ 3) ≤ 8 * W := by
    calc
      _ ≤ ∑ x ∈ I, 8 * w (centeredSite x) := by
        apply Finset.sum_le_sum
        intro x hx
        have hx₀ : 0 < r x := zero_lt_one.trans_le (hr x hx)
        change 1 / r x ^ 3 ≤ 8 * (1 / (1 + r x) ^ 3)
        rw [show 8 * (1 / (1 + r x) ^ 3) = 8 / (1 + r x) ^ 3 by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have h := pow_le_pow_left₀ (by positivity) (show 1 + r x ≤ 2 * r x by linarith [hr x hx]) 3
        rw [mul_pow] at h
        simpa only [one_mul, show (2 : ℝ) ^ 3 = 8 by norm_num] using h
      _ ≤ _ := by
        rw [← Finset.mul_sum, sum_centered]
        exact mul_le_mul_of_nonneg_left
          (summable_radius_cube.sum_le_tsum _ fun x _ => hw x) (by norm_num)
  have hsum1 : (∑ x ∈ I, 1 / r x) ≤ 32 * (s : ℝ) := by
    change (∑ x ∈ I, (fun z : Lattice => 1 / latticeRadius z) (centeredSite x)) ≤ _
    rw [sum_centered s I (fun z => 1 / latticeRadius z)]
    refine (finite_inverse_radius_sum_le s _ ?_).trans (by linarith only [hs₁])
    intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hz
    exact latticeRadius_centeredSite_le s x
  have hcard : (I.card : ℝ) ≤ (s : ℝ) ^ 2 := by
    have h := Finset.card_le_univ I
    simp only [Fintype.card_prod, ZMod.card] at h
    exact_mod_cast (by simpa only [pow_two] using h : I.card ≤ s ^ 2)
  have hsum :
      (∑ x ∈ I,
        (1 / ((s : ℝ) ^ 2 * r x ^ 3) + 1 / ((s : ℝ) ^ 3 * r x) + 1 / (s : ℝ) ^ 4)) =
        (∑ x ∈ I, 1 / r x ^ 3) / (s : ℝ) ^ 2 +
          (∑ x ∈ I, 1 / r x) / (s : ℝ) ^ 3 + (I.card : ℝ) / (s : ℝ) ^ 4 := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_div, mul_one_div]
    rw [show (∑ x ∈ I, 1 / ((s : ℝ) ^ 2 * r x ^ 3)) =
        ∑ x ∈ I, 1 / r x ^ 3 / (s : ℝ) ^ 2 from
          Finset.sum_congr rfl fun x _ => by ring]
    rw [show (∑ x ∈ I, 1 / ((s : ℝ) ^ 3 * r x)) = ∑ x ∈ I, 1 / r x / (s : ℝ) ^ 3 from
      Finset.sum_congr rfl fun x _ => by ring]
  change _ ≤ (8 * W + 33) / (s : ℝ) ^ 2
  rw [hsum]
  refine (add_le_add
    (add_le_add (div_le_div_of_nonneg_right hsum3 (by positivity))
      (div_le_div_of_nonneg_right hsum1 (by positivity)))
    (div_le_div_of_nonneg_right hcard (by positivity))).trans_eq ?_
  field_simp
  ring

private theorem inner_energy_sum (K : ℝ) (hK : 0 < K)
    (hinner : ∀ (s : ℕ) [NeZero s], 3 ≤ s → ∀ x : Site s s,
      let r := latticeRadius (centeredSite x)
      1 ≤ r → r ≤ (s : ℝ) / 4 →
      |torusEnergySquare s x - planeEnergySquare (centeredSite x) +
        1 / (Real.pi ^ 3 * (s : ℝ) ^ 2 * r ^ 2)| ≤
        K * (1 / ((s : ℝ) ^ 2 * r ^ 3) + 1 / ((s : ℝ) ^ 3 * r) + 1 / (s : ℝ) ^ 4))
    (s : ℕ) [NeZero s] (hs : 3 ≤ s) :
    let I := innerGreenSites s
    let a := 1 / (Real.pi ^ 3 * (s : ℝ) ^ 2)
    |(∑ x ∈ I, (torusEnergySquare s x - planeEnergySquare (centeredSite x))) +
      a * (∑ x ∈ I, (latticeRadius (centeredSite x) ^ 2)⁻¹)| ≤
      (K * (8 * (∑' x : Lattice, 1 / (1 + latticeRadius x) ^ 3) + 33)) / (s : ℝ) ^ 2 := by
  intro I a
  have hs₀ : 0 < (s : ℝ) := by exact_mod_cast NeZero.pos s
  let r (x : Site s s) := latticeRadius (centeredSite x)
  let E (x : Site s s) := torusEnergySquare s x - planeEnergySquare (centeredSite x) +
    1 / (Real.pi ^ 3 * (s : ℝ) ^ 2 * r x ^ 2)
  have hEq : (∑ x ∈ I, E x) =
      (∑ x ∈ I, (torusEnergySquare s x - planeEnergySquare (centeredSite x))) +
        a * (∑ x ∈ I, (r x ^ 2)⁻¹) := by
    unfold E
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold a
    ring
  rw [← hEq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ I,
        K * (1 / ((s : ℝ) ^ 2 * r x ^ 3) + 1 / ((s : ℝ) ^ 3 * r x) + 1 / (s : ℝ) ^ 4) := by
      refine Finset.sum_le_sum fun x hx => ?_
      exact hinner s hs x (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hx).2.2
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (inner_error_weight_sum s) hK.le

private theorem far_energy_sum (B : ℝ) (hB : 0 ≤ B)
    (hplane : ∀ x, planeEnergySquare x ≤ B / (1 + latticeRadius x) ^ 4)
    (s : ℕ) [NeZero s]
    (htorus : ∀ x : Site s s, torusEnergySquare s x ≤ B / (1 + latticeRadius (centeredSite x)) ^ 4)
    (F : Finset (Site s s)) (hF : ∀ x ∈ F, (s : ℝ) / 4 < latticeRadius (centeredSite x)) :
    |∑ x ∈ F, (torusEnergySquare s x - planeEnergySquare (centeredSite x))| ≤
      (2048 * B) / (s : ℝ) ^ 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ F, (2 * B) * (1 / (1 + latticeRadius (centeredSite x)) ^ 4) := by
      apply Finset.sum_le_sum
      intro x _
      have h := abs_sub_le (torusEnergySquare s x) 0 (planeEnergySquare (centeredSite x))
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (torusEnergySquare_nonneg s x),
        abs_of_nonneg (planeEnergySquare_nonneg _)] at h
      refine h.trans ((add_le_add (htorus x) (hplane _)).trans_eq ?_)
      ring
    _ ≤ _ := by
      rw [← Finset.mul_sum, sum_centered s F (fun z => 1 / (1 + latticeRadius z) ^ 4)]
      have h (z : Lattice) (hz : z ∈ F.map (centeredEmbedding s)) :
          (s : ℝ) / 4 < latticeRadius z := by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
        exact hF x hx
      exact (mul_le_mul_of_nonneg_left (finite_tail_sum s _ h) (by positivity)).trans_eq (by ring)

private theorem outside_centered_radius (s : ℕ) [NeZero s] (x : Lattice)
    (hx : x ∉ (Finset.univ : Finset (Site s s)).map (centeredEmbedding s)) :
    (s : ℝ) / 4 < latticeRadius x := by
  have hs₀ : 0 < (s : ℝ) := by exact_mod_cast NeZero.pos s
  by_contra! h
  apply hx
  exact Finset.mem_map.mpr ⟨reduceSite s s x, Finset.mem_univ _,
    centeredSite_reduce_of_radius_lt s x (h.trans_lt (by linarith))⟩

private theorem outside_tail_majorant (s : ℕ) [NeZero s] (S : Finset Lattice)
    (hTail : ∀ x ∉ S, (s : ℝ) / 4 < latticeRadius x)
    (B : ℝ) (hB : 0 ≤ B)
    (hplane : ∀ x, planeEnergySquare x ≤ B / (1 + latticeRadius x) ^ 4) :
    (∑' x : {x : Lattice // x ∉ S}, planeEnergySquare x.1) ≤
      (1024 * B) / (s : ℝ) ^ 2 := by
  let A := {z : Lattice // z ∉ S}
  let T := {z : Lattice // (s : ℝ) / 4 < latticeRadius z}
  let e (x : A) : T := ⟨x.1, hTail x.1 x.2⟩
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun z : T => z.1) h)
  let w (z : T) := B * (1 / (1 + latticeRadius z.1) ^ 4)
  have hw (z : T) : 0 ≤ w z := by
    have := latticeRadius_nonneg z.1
    dsimp [w]
    positivity
  have hW : Summable w := ((summable_inverse_radius (m := 4) (by decide)).subtype _).mul_left B
  have hP : Summable (fun x : A => planeEnergySquare x.1) :=
    planeEnergy_square_summable.subtype _
  have hpoint (x : A) : planeEnergySquare x.1 ≤ w (e x) := by
    simpa only [w, e, mul_one_div] using hplane x.1
  calc
    _ ≤ ∑' z : T, w z := Summable.tsum_le_tsum_of_inj e he (fun z _ => hw z) hpoint hP hW
    _ ≤ _ := by
      unfold w
      rw [tsum_mul_left, mul_comm 1024 B, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (inverse_radius_four_tail s) hB

private theorem outside_energy_sum (B : ℝ) (hB : 0 ≤ B)
    (hplane : ∀ x, planeEnergySquare x ≤ B / (1 + latticeRadius x) ^ 4)
    (s : ℕ) [NeZero s] :
    let S := (Finset.univ : Finset (Site s s)).map (centeredEmbedding s)
    |∑' x : {x : Lattice // x ∉ S}, planeEnergySquare x.1| ≤ (1024 * B) / (s : ℝ) ^ 2 := by
  intro S
  let A := {x : Lattice // x ∉ S}
  have hNonneg : 0 ≤ ∑' x : A, planeEnergySquare x.1 :=
    tsum_nonneg (fun x : A => planeEnergySquare_nonneg x.1)
  change |∑' x : A, planeEnergySquare x.1| ≤ _
  rw [abs_of_nonneg hNonneg]
  exact outside_tail_majorant s S (outside_centered_radius s) B hB hplane

/-- Summing the pointwise energy-square expansion yields the logarithmic correction. -/
theorem energy_sum_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) [NeZero s], 3 ≤ s →
      |(∑ x : Site s s, torusEnergySquare s x) - (∑' x, planeEnergySquare x) +
        2 * Real.log s / (Real.pi ^ 2 * (s : ℝ) ^ 2)| ≤ C / (s : ℝ) ^ 2 := by
  classical
  obtain ⟨K, hK, hinner⟩ := inner_energy_expansion
  obtain ⟨B, hB, hplane, htorus⟩ := energy_square_decay
  obtain ⟨D, hD, hlog⟩ := radial_harmonic_sum
  let W : ℝ := ∑' x : Lattice, 1 / (1 + latticeRadius x) ^ 3
  have hW : 0 ≤ W := tsum_nonneg fun x => by
    have := latticeRadius_nonneg x
    positivity
  let C := K * (8 * W + 33) + 2048 * B + 1 + 1024 * B + D / Real.pi ^ 3
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro s _ hs
  have hs₀ : 0 < (s : ℝ) := by exact_mod_cast NeZero.pos s
  let I := innerGreenSites s
  let F := (Finset.univ.erase (0 : Site s s)) \ I
  let S := (Finset.univ : Finset (Site s s)).map (centeredEmbedding s)
  let E (x : Site s s) := torusEnergySquare s x - planeEnergySquare (centeredSite x)
  let O := ∑' x : {x : Lattice // x ∉ S}, planeEnergySquare x.1
  let H := ∑ x ∈ I, (latticeRadius (centeredSite x) ^ 2)⁻¹
  let a : ℝ := 1 / (Real.pi ^ 3 * (s : ℝ) ^ 2)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hcenter0 : centeredSite (0 : Site s s) = 0 := by
    ext i
    fin_cases i <;> simp [centeredSite]
  have hI : I ⊆ Finset.univ.erase (0 : Site s s) := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro he
    have h := (Finset.mem_filter.mp hx).2.1
    rw [he, hcenter0, latticeRadius_zero] at h
    norm_num at h
  have hF (x : Site s s) (hx : x ∈ F) : (s : ℝ) / 4 < latticeRadius (centeredSite x) := by
    have he := Finset.mem_sdiff.mp hx
    by_contra! hn
    apply he.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hn⟩
    apply latticeRadius_ge_one
    intro hz
    apply Finset.ne_of_mem_erase he.1
    rw [← reduce_centeredSite s x, hz, map_zero]
  have hP : (∑' x, planeEnergySquare x) =
      (∑ x : Site s s, planeEnergySquare (centeredSite x)) + O := by
    have h := planeEnergy_square_summable.sum_add_tsum_subtype_compl S
    rw [← sum_centered] at h
    exact h.symm
  have hSites : (∑ x : Site s s, E x) = (∑ x ∈ I, E x) + (∑ x ∈ F, E x) + E 0 := by
    have h := Finset.sum_sdiff (f := E) hI
    have hz := Finset.sum_erase_add Finset.univ E (Finset.mem_univ (0 : Site s s))
    dsimp only [F]
    rw [add_comm (∑ x ∈ I, E x), h, hz]
  have hInner : |(∑ x ∈ I, E x) + a * H| ≤ K * (8 * W + 33) / (s : ℝ) ^ 2 :=
    inner_energy_sum K hK hinner s hs
  have hFar : |∑ x ∈ F, E x| ≤ 2048 * B / (s : ℝ) ^ 2 :=
    far_energy_sum B hB.le hplane s (htorus s hs) F hF
  have hOrigin : |E 0| ≤ 1 / (s : ℝ) ^ 2 := by
    dsimp only [E]
    rw [hcenter0]
    exact origin_energy_error s
  have hOutside : |O| ≤ 1024 * B / (s : ℝ) ^ 2 := outside_energy_sum B hB.le hplane s
  have hLogWeighted : |a * (H - 2 * Real.pi * Real.log s)| ≤
      (D / Real.pi ^ 3) / (s : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left (hlog s hs) ha).trans_eq (by dsimp [a]; ring)
  have hLogEq : 2 * Real.log s / (Real.pi ^ 2 * (s : ℝ) ^ 2) =
      a * (2 * Real.pi * Real.log s) := by
    dsimp [a]
    field_simp [Real.pi_ne_zero]
  rw [hP, sub_add_eq_sub_sub, ← Finset.sum_sub_distrib]
  change |(∑ x : Site s s, E x) - O + _| ≤ _
  rw [hSites, hLogEq]
  rw [show (∑ x ∈ I, E x) + (∑ x ∈ F, E x) + E 0 - O +
        a * (2 * Real.pi * Real.log s) =
      ((∑ x ∈ I, E x) + a * H) + (∑ x ∈ F, E x) + E 0 - O -
        a * (H - 2 * Real.pi * Real.log s) by ring]
  refine (abs_sub_le _ 0 _).trans ?_
  rw [sub_zero, zero_sub, abs_neg]
  refine (add_le_add (abs_sub_le _ 0 _) (le_refl _)).trans ?_
  rw [sub_zero, zero_sub, abs_neg]
  refine (add_le_add (add_le_add (abs_add_le _ _) (le_refl _)) (le_refl _)).trans ?_
  refine (add_le_add (add_le_add (add_le_add
    ((abs_add_le _ _).trans (add_le_add hInner hFar)) hOrigin) hOutside) hLogWeighted).trans_eq ?_
  unfold C
  ring

end SigmaModel.Bg.GreenBounds
