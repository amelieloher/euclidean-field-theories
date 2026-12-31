module

public import SigmaModel.Proofs.Del.CompactProfile.Coordinates
public import SigmaModel.Proofs.Geom.Sampling.RowSum
public import SigmaModel.Proofs.Lift.Chart.Fourier
public import SigmaModel.Proofs.Obs.Loads.Distance

/-!
# Periodization of a compact perturbation of a constant
P2:L3984–3986 for DelCompactProfileEnergy.
-/

public section

namespace SigmaModel.DelCompactProfileEnergy

noncomputable section

variable {R : ℕ} [NeZero R]

private theorem stepNorm_add_le (z d : Lattice) :
    stepNorm (z + d) ≤ stepNorm z + stepNorm d := by
  simp only [stepNorm, Pi.add_apply]
  omega

private theorem shifted_lift {p : Site R R} (x : Site R R) (d : Lattice)
    (h : 2 * (stepNorm (faceLift p x) + stepNorm d) < R) :
    faceLift p (x + (Periods.square R R).proj d) = faceLift p x + d := by
  have h' := faceLift_project p (faceLift p x + d) (by
    have hh := stepNorm_add_le (faceLift p x) d
    omega)
  rwa [faceProject_add, faceProject_lift] at h'

private theorem folded_row_read (κ : Lattice → ℝ) (hκ : Summable (fun z => |κ z|))
    (x : Site R R) (g : Site R R → ℝ) :
    (∑ y, Pred.planeFold R (convKer κ) x y * g y) =
      ∑' d : Lattice, κ d * g (x + (Periods.square R R).proj d) := by
  let T := Periods.square R R
  have hg : ∀ y, |g y| ≤ ∑ z, |g z| :=
    fun y => Finset.single_le_sum (f := fun z => |g z|)
      (fun z _ => abs_nonneg _) (Finset.mem_univ y)
  have hs : Summable (fun d : Lattice => κ d * g (x + T.proj d)) := by
    refine (hκ.mul_right (∑ z, |g z|)).of_norm_bounded fun d => ?_
    rw [Real.norm_eq_abs, abs_mul]
    gcongr
    exact hg _
  simpa only [tsum_fintype] using calc
    (∑' y, Pred.planeFold R (convKer κ) x y * g y) =
        ∑' y, ∑' d : {d : Lattice // x + T.proj d = y}, κ d * g (x + T.proj d) := by
      apply tsum_congr
      intro y
      rw [Pred.planeFold, LiftChartBounds.fold_conv_displacement, ← tsum_mul_right]
      let e : {d : Lattice // T.proj d = y - x} ≃ {d : Lattice // x + T.proj d = y} :=
        Equiv.subtypeEquivRight fun d => by rw [eq_sub_iff_add_eq, add_comm]
      rw [← e.tsum_eq]
      exact tsum_congr fun d => by rw [(e d).property]; rfl
    _ = _ := (hs.hasSum.tsum_fiberwise (fun d => x + T.proj d)).tsum_eq

section Function

variable {F : Type*} [SeminormedAddCommGroup F]

@[expose] def chordRow (f : Lattice → F) (d z : Lattice) : ℝ :=
  ‖f (z + d) - f z‖ ^ 2

private def torusRow (f : Lattice → F) (p : Site R R) (d : Lattice) (x : Site R R) : ℝ :=
  ‖f (faceLift p (x + (Periods.square R R).proj d)) - f (faceLift p x)‖ ^ 2

private theorem chord_mem_lifts (p : Site R R) {S : Finset Lattice} {f : Lattice → F}
    {c : F} (hf : ∀ z ∉ S, f z = c) {N : ℕ} (hS : ∀ z ∈ S, stepNorm z ≤ N)
    (d z : Lattice) (h : 2*(N + stepNorm d) < R)
    (hz : z ∉ Finset.univ.map ⟨faceLift p, faceLift_injective p⟩) :
    chordRow f d z = 0 := by
  have h₁ : z ∉ S := by
    intro hm
    have he := faceLift_project p z (by have := hS z hm; omega)
    exact hz (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, he⟩)
  have h₂ : z + d ∉ S := by
    intro hm
    have hh := stepNorm_add_le (z + d) (-d)
    rw [add_neg_cancel_right, ObsLoads.stepNorm_neg] at hh
    have he := faceLift_project p z (by have := hS (z+d) hm; omega)
    exact hz (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, he⟩)
  simp [chordRow, hf _ h₁, hf _ h₂]

private theorem chordRow_small (p : Site R R) {S : Finset Lattice} {f : Lattice → F}
    {c : F} (hf : ∀ z ∉ S, f z = c) {N : ℕ} (hS : ∀ z ∈ S, stepNorm z ≤ N)
    (d : Lattice) (h : 2*(N + stepNorm d) < R) (x : Site R R) :
    torusRow f p d x = chordRow f d (faceLift p x) := by
  let z := faceLift p x
  let y := x + (Periods.square R R).proj d
  let w := faceLift p y
  have hproj : faceProject p (z + d) = y := by simp [faceProject_add, z, y, faceProject_lift]
  by_cases hz : z ∈ S
  · have hh : 2 * (stepNorm (faceLift p x) + stepNorm d) < R := by
      change 2 * (stepNorm z + stepNorm d) < R
      have := hS z hz
      omega
    rw [torusRow, shifted_lift x d hh]
    rfl
  by_cases hd : z+d ∈ S
  · have hw : w = z+d := by
      change faceLift p y = _
      rw [← hproj, faceLift_project _ _ (by have := hS _ hd; omega)]
    change ‖f w - f z‖ ^ 2 = ‖f (z+d) - f z‖ ^ 2
    rw [hw]
  by_cases hw : w ∈ S
  · have hh : x = y + (Periods.square R R).proj (-d) := by simp [y, add_assoc]
    have hb : 2 * (stepNorm (faceLift p y) + stepNorm (-d)) < R := by
      rw [ObsLoads.stepNorm_neg]
      change 2 * (stepNorm w + stepNorm d) < R
      have := hS w hw
      omega
    have he : z = w - d := (congrArg (faceLift p) hh).trans
      ((shifted_lift y (-d) hb).trans (by rfl))
    have : w = z+d := by rw [he, sub_add_cancel]
    change ‖f w - f z‖ ^ 2 = ‖f (z+d) - f z‖ ^ 2
    rw [this]
  · change ‖f w - f z‖ ^ 2 = ‖f (z+d) - f z‖ ^ 2
    rw [hf _ hw, hf _ hz, hf _ hd]

private theorem sum_chordRow_small (p : Site R R) {S : Finset Lattice} {f : Lattice → F}
    {c : F} (hf : ∀ z ∉ S, f z = c) {N : ℕ} (hS : ∀ z ∈ S, stepNorm z ≤ N)
    (d : Lattice) (h : 2*(N + stepNorm d) < R) :
    ∑ x, torusRow f p d x = ∑' z, chordRow f d z := by
  rw [tsum_eq_sum (fun z hz => chord_mem_lifts p hf hS d z h hz), Finset.sum_map]
  exact Finset.sum_congr rfl fun x _ => chordRow_small p hf hS d h x

private theorem row_bound {X : Type*} (e : X ≃ X) (f : X → F)
    (S : Finset X) {c : F} (hf : ∀ x ∉ S, f x = c) (hn : ∀ x, ‖f x‖ ≤ 1) :
    Summable (fun x => ‖f (e x) - f x‖ ^ 2) ∧
      ∑' x, ‖f (e x) - f x‖ ^ 2 ≤ 8 * (S.card : ℝ) := by
  classical
  let A := S ∪ S.map e.symm.toEmbedding
  have hzero (x) (hx : x ∉ A) : ‖f (e x) - f x‖ ^ 2 = 0 := by
    have h₁ : x ∉ S := fun h => hx (Finset.mem_union_left _ h)
    have h₂ : e x ∉ S := fun h => hx (Finset.mem_union_right _
      (Finset.mem_map.mpr ⟨e x, h, e.symm_apply_apply x⟩))
    simp [hf _ h₁, hf _ h₂]
  have hbound (x : X) : |‖f (e x) - f x‖ ^ 2| ≤ 4 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (hn _) (hn _))) 2).trans (by norm_num)
  obtain ⟨hs, hb⟩ := Sampling.finite_abs_sum A _ hzero (fun x _ => hbound x)
  have he (x : X) : |‖f (e x) - f x‖ ^ 2| = ‖f (e x) - f x‖ ^ 2 :=
    abs_of_nonneg (sq_nonneg _)
  simp only [he] at hs hb
  refine ⟨hs, hb.trans ?_⟩
  have h := Finset.card_union_le S (S.map e.symm.toEmbedding)
  rw [Finset.card_map] at h
  have h' : (A.card : ℝ) ≤ S.card + S.card := by exact_mod_cast h
  linarith

/-- Short displacements are read exactly. The third moment controls the remaining error. -/
theorem folded_chords_compare (p : Site R R) {f : Lattice → F} (S : Finset Lattice)
    {c : F} (hf : ∀ z ∉ S, f z = c) (hn : ∀ z, ‖f z‖ ≤ 1)
    {N : ℕ} (hS : ∀ z ∈ S, stepNorm z ≤ N) {s : ℝ} (hs : 0 < s)
    (hR : 2 * ((N : ℝ) + s) < R)
    {κ : Lattice → ℝ} (hκ : Summable (fun d => |κ d| * (1 + (stepNorm d : ℝ)) ^ 3))
    (hplane : Summable (fun dz : Lattice × Lattice => |κ dz.1 * chordRow f dz.1 dz.2|)) :
    |(∑ x : Site R R, ∑ y, Pred.planeFold R (convKer κ) x y *
        ‖f (faceLift p y) - f (faceLift p x)‖ ^ 2) -
      ∑' dz : Lattice × Lattice, κ dz.1 * chordRow f dz.1 dz.2| ≤
        16 * (S.card : ℝ) / s ^ 3 * ∑' d, |κ d| * (1 + (stepNorm d : ℝ)) ^ 3 := by
  classical
  let g (d : Lattice) := ∑ x, torusRow f p d x
  let j (d : Lattice) := ∑' z, chordRow f d z
  let W (d : Lattice) := |κ d| * (1 + (stepNorm d : ℝ)) ^ 3
  have habs : Summable (fun d => |κ d|) := hκ.of_nonneg_of_le (fun _ => abs_nonneg _) fun _ =>
    le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have hg (d : Lattice) : 0 ≤ g d ∧ g d ≤ 8 * (S.card : ℝ) := by
    let V := S.image (faceProject p)
    have hV (x) (hx : x ∉ V) : f (faceLift p x) = c := by
      apply hf
      intro hh
      exact hx (Finset.mem_image.mpr ⟨_, hh, faceProject_lift p x⟩)
    obtain ⟨_, h⟩ := row_bound (Equiv.addRight ((Periods.square R R).proj d))
      (f ∘ faceLift p) V hV (fun x => hn (faceLift p x))
    rw [tsum_fintype] at h
    exact ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, h.trans
      (by gcongr; exact Finset.card_image_le)⟩
  have hj (d : Lattice) : 0 ≤ j d ∧ j d ≤ 8 * (S.card : ℝ) :=
    ⟨tsum_nonneg fun _ => sq_nonneg _, (row_bound (Equiv.addRight d) f S hf hn).2⟩
  have hsrow (x : Site R R) : Summable (fun d => κ d * torusRow f p d x) := by
    refine (habs.mul_right 4).of_norm_bounded fun d => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ torusRow f p d x by
      unfold torusRow; positivity)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold torusRow
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (hn _) (hn _))) 2).trans (by norm_num)
  have htorus : (∑ x : Site R R, ∑ y, Pred.planeFold R (convKer κ) x y *
      ‖f (faceLift p y) - f (faceLift p x)‖ ^ 2) = ∑' d, κ d * g d := by
    simp_rw [folded_row_read κ habs]
    change (∑ x, ∑' d, κ d * torusRow f p d x) = _
    rw [← Summable.tsum_finsetSum (fun x _ => hsrow x)]
    simp [g, torusRow, Finset.mul_sum]
  have hpl : (∑' dz : Lattice × Lattice, κ dz.1 * chordRow f dz.1 dz.2) =
      ∑' d, κ d * j d := by
    rw [hplane.of_abs.tsum_prod]
    simp [j, tsum_mul_left]
  have hterm (d : Lattice) :
      ‖κ d * g d - κ d * j d‖ ≤ (16 * (S.card : ℝ) / s ^ 3) * W d := by
    by_cases hd : (stepNorm d : ℝ) ≤ s
    · have he := sum_chordRow_small p hf hS d
        (by exact_mod_cast (show (2 : ℝ) * ((N : ℝ) + stepNorm d) < R by linarith))
      change g d = j d at he
      rw [he, sub_self, norm_zero]
      positivity
    · rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      have hh := (abs_sub (g d) (j d)).trans (by
        rw [abs_of_nonneg (hg d).1, abs_of_nonneg (hj d).1]
        linarith [(hg d).2, (hj d).2] : |g d| + |j d| ≤ 16 * (S.card : ℝ))
      refine (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans ?_
      dsimp [W]
      rw [show 16 * (S.card : ℝ) / s ^ 3 * (|κ d| * (1 + (stepNorm d : ℝ)) ^ 3) =
          (|κ d| * (16 * (S.card : ℝ))) * ((1 + (stepNorm d : ℝ)) ^ 3 / s ^ 3) by ring]
      apply le_mul_of_one_le_right (by positivity)
      exact (le_div_iff₀ (pow_pos hs 3)).2 (by
        simpa using pow_le_pow_left₀ hs.le (by linarith [lt_of_not_ge hd]) 3)
  have hgs : Summable (fun d => κ d * g d) := by
    simpa only [g, Finset.mul_sum] using summable_sum (s := Finset.univ) (fun x _ => hsrow x)
  have hjs : Summable (fun d => κ d * j d) := by
    simpa only [j, tsum_mul_left] using hplane.of_abs.prod
  rw [htorus, hpl, ← hgs.tsum_sub hjs]
  simpa only [Real.norm_eq_abs, tsum_mul_left] using
    tsum_of_norm_bounded (hκ.mul_left (16 * (S.card : ℝ) / s ^ 3)).hasSum hterm

end Function

end
end SigmaModel.DelCompactProfileEnergy
