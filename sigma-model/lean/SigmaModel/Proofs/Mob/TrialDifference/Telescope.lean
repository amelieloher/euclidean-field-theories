module

public import SigmaModel.Proofs.Mob.TrialDifference.Profile
public import SigmaModel.Proofs.Mob.TrialDifference.Moments

/-! The profile telescope in the conditional box (L5546–L5549). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobTrialDifference

open CostTuples FormCalc CostTraceLow

private theorem right_dir_norm {n R : ℕ} (a : Site R R) (s : ℕ)
    (η : Config (Site R R) n) : ‖mobRightDir a s η‖ ≤ 1 := by
  unfold mobRightDir meanDir
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  by_cases h : ‖∑ x ∈ square (a + ((s : ZMod R), 0)) s, (η x : Amb n)‖ = 0
  · simp [h]
  · rw [inv_mul_cancel₀ h]

/-- A single profile difference has an exterior moment controlled by its
internal edge bound times the coarse side and the child trace moment. -/
theorem one_level (hComplex : Bg.FormComplexify.Stmt) {n R L J l : ℕ} [NeZero R]
    (hn : 3 ≤ n) (hL : 2 ≤ L) (hl : l < J) (hd : L ^ J ∣ R)
    {β t h p T C₁ r : ℝ} (hβ : 0 < β) (ht : 0 < t) (hh : 0 < h)
    (hp : 1 ≤ p) (hT : 0 ≤ T) (hC₁ : 0 < C₁) (hr : 0 < r)
    (a : Site R R) (b : Site R R → ℂ)
    (hb : MobProfileBound (square a (L ^ J)) r C₁ ((L : ℝ) ^ J) b)
    (hmom : ∀ c : Site R R, eLpNorm (traceRatio (n := n) β h c (L ^ l))
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal T) :
    let Q := square a (L ^ J)
    let V := fun η (m : ℕ) => mobTrialProjected β t Q η
      (mobTrialRotation (mobRightDir a (L ^ J) η)) (averagedProfile a (L ^ J) (L ^ m) b)
    MobExteriorBound (n := n) β Q p
      (4 * C₁ * (L : ℝ) ^ (l+1) / r * (1 + ((n : ℝ) - 1) * T / t))
      (fun η E => ‖V η l - V η (l+1)‖ ≤ E) := by
  let Q := square a (L ^ J)
  let s := (L : ℝ) ^ J
  let v := L ^ l
  let d := L ^ (J-l)
  let I := Fin d × Fin d
  let c : I → Site R R := childSquareCorner a v
  let E (i : I) := square (c i) v
  let f (x : Site R R) := averagedProfile a (L ^ J) v b x -
    averagedProfile a (L ^ J) (L ^ (l+1)) b x
  have hv : 0 < v := pow_pos (by omega) _
  have hs : 0 < s := by dsimp [s]; positivity
  have he : v * d = L ^ J := by rw [← pow_add, Nat.add_sub_cancel' hl.le]
  have hR : v * d ≤ R := he ▸ Nat.le_of_dvd (NeZero.pos R) hd
  have hvR : v ≤ R := Nat.le_of_dvd (NeZero.pos R) ((pow_dvd_pow L hl.le).trans hd)
  have hpart := child_squares hR hv a
  have hsub (i : I) : E i ⊆ Q ∧ (E i).Nonempty := by
    simpa only [E, c, he, Q] using hpart.1 i
  have hcover (x : Site R R) (hx : x ∈ Q) : ∃ i, x ∈ E i := by
    exact hpart.2.2 x (he ▸ hx)
  have hc (i : I) : c i ∈ E i := mem_square_coords.mpr ⟨0, hv, 0, hv, by
    simp [squareCorner, ← Prod.zero_eq_mk]⟩
  let z (i : I) := f (c i)
  have hf (i : I) (x : Site R R) (hx : x ∈ E i) : f x = z i :=
    difference_const hL hl hd a b i x hx (c i) (hc i)
  have hz (x : Site R R) (hx : ∀ i, x ∉ E i) : f x = 0 := by
    have hx' : x ∉ Q := fun h => (hcover x h).elim fun i hi => hx i hi
    simp [f, averagedProfile, Q, hx']
  let M := 4 * (L : ℝ) ^ (l+1) * (C₁ / (s * r))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hedge (x : Site R R) (hx : x ∈ Q) (i : Fin 2) (hy : x + step R R i ∈ Q) :
      ‖b (x + step R R i) - b x‖ ≤ C₁ / (s * r) :=
    (le_div_iff₀ (mul_pos hs hr)).mpr (by
      rw [mul_comm]; exact hb.2 x hx i hy)
  have hzm (i : I) : ‖z i‖ ≤ M :=
    difference_bound hL hl hd a b _ (by positivity) hedge ((hsub i).1 (hc i))
  have hcard : (Fintype.card I : ℝ) * (v : ℝ) ^ 2 = s ^ 2 := by
    have hcast : (v : ℝ) * d = s := by
      dsimp [s]
      exact_mod_cast he
    change (Fintype.card (Fin d × Fin d) : ℝ) * (v : ℝ) ^ 2 = s ^ 2
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [← hcast]
    ring
  obtain ⟨F, hm, hOut, hLp, ha⟩ := level_envelope hComplex hn hβ ht hh hp hT
    Q v hv hvR I c hpart.2.1 hsub z f hf hz M s hM hs hzm hcard (fun i => hmom (c i))
  refine ⟨F, hm, hOut, ?_, ha.mono fun η hη => ⟨hη.1, ?_⟩⟩
  · refine hLp.trans (le_of_eq ?_)
    congr 1
    dsimp [M]
    field_simp
  · let e := mobRightDir a (L ^ J) η
    let A := mobTrialRotation e
    have hA : A.transpose = -A := by
      simp [A, mobTrialRotation, Matrix.transpose_sub, Matrix.transpose_vecMulVec, neg_sub]
    have hN := trial_rotation_norm (by omega : 0 < n) e (right_dir_norm a (L ^ J) η)
    change ‖mobTrialProjected β t Q η A (averagedProfile a (L ^ J) v b) -
      mobTrialProjected β t Q η A (averagedProfile a (L ^ J) (L ^ (l+1)) b)‖ ≤ F η
    rw [projected_sub hComplex (by omega : 0 < n) β t Q η A hA]
    exact hη.2 A hA hN

/-- A telescoping norm inequality for a finite sequence. -/
theorem norm_telescope {E : Type*} [SeminormedAddCommGroup E] (F : ℕ → E) (k : ℕ) :
    ‖F 0 - F k‖ ≤ ∑ l ∈ Finset.range k, ‖F l - F (l+1)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h := dist_triangle (F 0) (F k) (F (k+1))
    simp only [dist_eq_norm] at h
    exact h.trans (add_le_add_left ih _)

/-- Summing the exterior envelopes of the successive profile differences
gives an envelope for the difference from the level-k average. -/
theorem profile_telescope {n R L J k : ℕ} [NeZero R]
    (β t p : ℝ) (hp : 1 ≤ p) (a : Site R R) (b : Site R R → ℂ)
    (D : ℕ → ℝ) (hD : ∀ l < k, 0 ≤ D l)
    (hstep : ∀ l < k,
      let Q := square a (L ^ J)
      let V := fun η (m : ℕ) => mobTrialProjected β t Q η
        (mobTrialRotation (mobRightDir a (L ^ J) η)) (averagedProfile a (L ^ J) (L ^ m) b)
      MobExteriorBound (n := n) β Q p (D l) (fun η E => ‖V η l - V η (l+1)‖ ≤ E)) :
    MobExteriorBound (n := n) β (square a (L ^ J)) p (∑ l ∈ Finset.range k, D l)
      (fun η E => ‖mobTrialProjected β t (square a (L ^ J)) η
          (mobTrialRotation (mobRightDir a (L ^ J) η)) b -
        mobTrialProjected β t (square a (L ^ J)) η
          (mobTrialRotation (mobRightDir a (L ^ J) η))
          (fun x => ((costCellOf a (L ^ k) x).card : ℂ)⁻¹ *
            ∑ y ∈ costCellOf a (L ^ k) x, b y)‖ ≤ E) := by
  let Q := square a (L ^ J)
  let μ := torusLaw β R R n
  let V (η : Config (Site R R) n) (m : ℕ) := mobTrialProjected β t Q η
    (mobTrialRotation (mobRightDir a (L ^ J) η)) (averagedProfile a (L ^ J) (L ^ m) b)
  choose F hm hOut hLp ha using hstep
  let G (l : ℕ) : Config (Site R R) n → ℝ :=
    if h : l < k then F l h else 0
  have hG (l : ℕ) (hl : l < k) : G l = F l hl := by simp [G, hl]
  have hg : ∀ᵐ η ∂μ, ∀ l ∈ Finset.range k, 0 ≤ G l η ∧ ‖V η l - V η (l+1)‖ ≤ G l η := by
    apply (Finset.eventually_all _).mpr
    intro l hl
    rw [hG l (Finset.mem_range.mp hl)]
    exact ha l (Finset.mem_range.mp hl)
  refine ⟨fun η => ∑ l ∈ Finset.range k, G l η,
    Finset.measurable_sum _ (fun l hl => by
      rw [hG l (Finset.mem_range.mp hl)]; exact hm l (Finset.mem_range.mp hl)),
    ?_, ?_, ?_⟩
  · intro η η' he
    exact Finset.sum_congr rfl fun l hl => by
      rw [hG l (Finset.mem_range.mp hl)]
      exact hOut l (Finset.mem_range.mp hl) η η' he
  · exact finite_moment (ENNReal.one_le_ofReal.mpr hp) (Finset.range k) G D
      (fun l hl => hD l (Finset.mem_range.mp hl))
      (fun l hl => by rw [hG l (Finset.mem_range.mp hl)]
                      exact hLp l (Finset.mem_range.mp hl))
  · filter_upwards [hg] with η hη
    refine ⟨Finset.sum_nonneg fun l hl => (hη l hl).1, ?_⟩
    have h₀ : V η 0 = mobTrialProjected β t Q η
        (mobTrialRotation (mobRightDir a (L ^ J) η)) b := by
      apply projected_congr
      intro x hx
      simpa only [pow_zero] using averagedProfile_one a x b hx
    have hk : V η k = mobTrialProjected β t Q η
        (mobTrialRotation (mobRightDir a (L ^ J) η))
        (fun x => ((costCellOf a (L ^ k) x).card : ℂ)⁻¹ *
          ∑ y ∈ costCellOf a (L ^ k) x, b y) := by
      apply projected_congr
      intro x hx
      change x ∈ square a (L ^ J) at hx
      simp [averagedProfile, hx]
    rw [← h₀, ← hk]
    exact (norm_telescope (V η) k).trans (Finset.sum_le_sum fun l hl => (hη l hl).2)

end SigmaModel.MobTrialDifference

