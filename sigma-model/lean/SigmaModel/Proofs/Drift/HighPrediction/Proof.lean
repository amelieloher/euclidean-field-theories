module

public import SigmaModel.Proofs.Drift.HighPrediction.Estimate
public import SigmaModel.Proofs.Drift.HighPrediction.Rows
public import SigmaModel.Proofs.Obs.Grid.GridInstances

/-!
# `DriftHighPrediction`

L2310–L2315, L2334–L2340 and L2358–L2373. The prediction pullback
on the plane and compatible quotients has a diagonal factor of order
`L^(3-m)`. The other terms are estimated by the Ward identity.
-/

public section

open scoped ENNReal Matrix

namespace SigmaModel.DriftHighPrediction

noncomputable section

private theorem plane_dist_eq : Periods.plane.dist = fun x y => euclNorm (y - x) :=
  funext fun x => funext (plane_dist x)

private theorem fold_plane (p : Lattice → Lattice → ℝ) :
    foldKernel Periods.plane.lift Periods.plane.proj p = p := by
  funext x y
  refine (tsum_eq_single (⟨y, rfl⟩ : {u // Periods.plane.proj u = y}) ?_).trans rfl
  intro z hz
  exfalso
  apply hz
  exact Subtype.ext z.property

private theorem summable_all_directions {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    {p : Lattice → Lattice → ℝ} {h a C : ℝ} (hh : 0 < h) (ha : 0 < a) (hC : 0 < C)
    (hr : RowEstimate Periods.plane.dist Periods.plane.dist
      (Periods.plane.blockOf (ordinaryGrid φ L) Periods.plane) p h a C L)
    {d k : ℕ} (hk : k ≤ 6) {T : DriftTensor d Lattice (k + 1)}
    (hT : IsDriftTensor h T) (I : Fin (k + 1) → Lattice) (w : Fin (k + 1) → Amb d) :
    Summable (fun J => (∏ i, p (J i) (I i)) * T J w) := by
  let b i := 1 + ‖w i‖
  let u i := (b i)⁻¹ • w i
  have hb i : 0 < b i := by dsimp [b]; positivity
  have hu (i : Fin (k + 1)) : ‖u i‖ ≤ 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hb i)]
    exact inv_mul_le_one_of_le₀ (by dsimp [b]; linarith [norm_nonneg (w i)]) (hb i).le
  have hw : (fun i => b i • u i) = w := by
    funext i
    simp [u, smul_smul, ne_of_gt (hb i)]
  have hf : driftTensorNorm Periods.plane.dist h T ≠ ∞ := by
    simpa only [plane_dist_eq] using hT.1.ne
  have hs := prediction_summable_unit hL Periods.plane Periods.plane (plane_coarse φ L)
    hh ha hC hr hk I ENNReal.toReal_nonneg (fun J => T J u) (fun J => entry_le hf J u hu)
  have he (J : Fin (k + 1) → Lattice) : T J w = (∏ i, b i) * T J u := by
    obtain ⟨A, hA⟩ := hT.2.1 J
    rw [hA, hA, ← hw, A.map_smul_univ, smul_eq_mul]
  exact (hs.mul_right (∏ i, b i)).congr (fun J => by rw [he]; ring)

private theorem lower_norm_finite {d n : ℕ} {X : Type} (dist : X → X → ℝ) {h : ℝ}
    (T : DriftTensors d X) (hn : n = 2 ∨ n = 4) {l : ℕ} (hl : l = 1 ∨ l = 3) (hlt : l < n + 1) :
    driftTensorNorm dist h (T.entry (l + 1)) ≤ driftTensorNorm dist h (T.entry 2) +
      (if n = 4 then driftTensorNorm dist h (T.entry 4) else 0) := by
  rcases hl with rfl | rfl
  · exact le_add_of_nonneg_right (by positivity)
  · have he : n = 4 := by rcases hn <;> omega
    simp only [he, ite_true]
    exact le_add_of_nonneg_left (by positivity)

private theorem estimate_norm {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X]
    {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L) (P : Periods X) (Q : Periods Y)
    (hP : P.IsCoarse (ordinaryGrid φ L) Q) {p : X → Y → ℝ} {h a C A B W : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hC : 0 < C) (hA : 0 < A) (hB : 0 < B) (hW₀ : 0 ≤ W)
    (hr : RowEstimate P.dist Q.dist (P.blockOf (ordinaryGrid φ L) Q) p h a C L)
    {d n : ℕ} (hn : n = 2 ∨ n = 4)
    (hdiag : diagonalConstant h a C (n + 1) ≤ A)
    (hlower : lowerConstant h a C L W (n + 1) ≤ B)
    (T : DriftTensors d X) (hW : HasDriftWardAt T (n + 1))
    (hS : ∀ J w (σ : Equiv.Perm (Fin (n + 2))),
      T.entry (n + 2) (J ∘ σ) (w ∘ σ) = T.entry (n + 2) J w)
    (hN : driftTensorNorm P.dist h (T.entry (n + 2)) ≠ ∞)
    (hrem : ∀ (I : Fin (n + 1) → X) (u : Fin (n + 1) → Amb d) (w : Amb d),
      (∀ i, ‖u i‖ ≤ 1) → ‖w‖ ≤ 1 → ∀ R : ℝ, 0 ≤ R →
      (∀ l, l = 1 ∨ l = 3 → l < n + 1 →
        driftTensorNorm P.dist h (T.entry (l + 1)) ≠ ∞ ∧
          (driftTensorNorm P.dist h (T.entry (l + 1))).toReal ≤ R) →
        |driftWardRemainder T I u w| ≤ W * R * Real.exp (-h * tupleDiameter P.dist I)) :
    let N j := driftTensorNorm P.dist h (T.entry j)
    driftTensorNorm Q.dist (a / 4) (driftTensorPrediction p (T.entry (n + 2))) ≤
      ENNReal.ofReal (A / (L : ℝ) ^ (n - 1)) * N (n + 2) +
        ENNReal.ofReal B * (N 2 + if n = 4 then N 4 else 0) := by
  let N j := driftTensorNorm P.dist h (T.entry j)
  let E := N 2 + (if n = 4 then N 4 else 0)
  let A' := A / (L : ℝ) ^ (n - 1)
  change _ ≤ ENNReal.ofReal A' * N (n + 2) + ENNReal.ofReal B * E
  by_cases hE : E = ∞
  · rw [hE, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hB)), add_top]
    exact le_top
  have hfin (l : ℕ) (hl : l = 1 ∨ l = 3) (hlt : l < n + 1) :
      N (l + 1) ≠ ∞ ∧ (N (l + 1)).toReal ≤ E.toReal := by
    have he := lower_norm_finite P.dist T hn hl hlt (h := h)
    exact ⟨ne_top_of_le_ne_top hE he, ENNReal.toReal_mono hE he⟩
  have hA' : 0 ≤ A' := by dsimp only [A']; positivity
  have hreal : ENNReal.ofReal (A' * (N (n + 2)).toReal + B * E.toReal) =
      ENNReal.ofReal A' * N (n + 2) + ENNReal.ofReal B * E := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hA', ENNReal.ofReal_mul hB.le, ENNReal.ofReal_toReal hN,
      ENNReal.ofReal_toReal hE]
  rw [← hreal]
  apply norm_le_of_entry_le
  intro I w hw
  refine (unit_prediction_bound hL P Q hP hh ha hC hr hn T hW hS
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hW₀ (fun J u hu => entry_le hN J u hu)
    (fun J u v hu hv => hrem J u v hu hv E.toReal ENNReal.toReal_nonneg hfin)
    I w hw).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdiag (by positivity))
      ENNReal.toReal_nonneg
  · exact mul_le_mul_of_nonneg_right hlower ENNReal.toReal_nonneg

private theorem row_estimate {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L) {P : Periods X} {Q : Periods Y}
    (hP : P.IsCoarse (ordinaryGrid φ L) Q)
    {p : Lattice → Lattice → ℝ} {r M h : ℝ} (hr : 0 < r) (hM : 0 < M) (hh : 0 < h)
    (hLh : 8 * r / L ≤ h / 24)
    (ht : ∀ x Y Z, p (x + (ordinaryGrid φ L).mat *ᵥ Z) (Y + Z) = p x Y)
    (hv : ∀ x Y, |p x Y| ≤ M * Real.exp (-r * euclNorm ((ordinaryGrid φ L).index x - Y)))
    (hd : ∀ x Y j, |p (x + unitStep j) Y - p x Y| ≤
      M / L * Real.exp (-r * euclNorm ((ordinaryGrid φ L).index x - Y))) :
    RowEstimate P.dist Q.dist (P.blockOf (ordinaryGrid φ L) Q) (foldKernel P.lift Q.proj p)
      h (r / 2) ((2 * M * latticeExpSum (r / 2) * Real.exp (4 * r)) * (1 + 24 / h)) L := by
  obtain ⟨hv', hd'⟩ := folded_rows (ordinaryGrid_isLawful φ hL) P Q hP ht hr hM hv hd
  let b := 2 * M * latticeExpSum (r / 2) * Real.exp (4 * r)
  have hb : 0 ≤ b := by
    have hs := latticeExpSum_pos (half_pos hr)
    dsimp [b]
    positivity
  constructor
  · intro x Y
    exact (hv' x Y).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hb (by
        have hp : 0 ≤ (24 : ℝ) / h := by positivity
        linarith only [hp]))
      (Real.exp_nonneg _))
  · intro x y Y
    exact (hd' x y Y).trans (absorb_difference (Nat.cast_pos.mpr hL) hb hh
      (dist_nonneg P x y) hLh)

end

end SigmaModel.DriftHighPrediction

namespace SigmaModel

open DriftHighPrediction

theorem DriftHighPrediction.proof_of (hSchur : DriftSchurBounds.Stmt) :
    DriftHighPrediction.Stmt := by
  intro φ hφ F d _
  obtain ⟨r, h₀, hr, hh₀, hSchur'⟩ := hSchur φ hφ F
  obtain ⟨Agrid, Lgrid, hgrid⟩ := GridInstances.proof φ hφ
  obtain ⟨W₃, hW₃, hw₃⟩ := wardRemainder_bound d 3 (Or.inl rfl)
  obtain ⟨W₅, hW₅, hw₅⟩ := wardRemainder_bound d 5 (Or.inr rfl)
  let a := r / 2
  have ha : 0 < a := half_pos hr
  refine ⟨a / 4, h₀, by positivity, hh₀, ?_⟩
  intro h hh hh'
  obtain ⟨ε, M, hε, hM, Lschur, hs⟩ := hSchur' h hh hh'
  obtain ⟨Lrate, hLrate⟩ := exists_nat_ge (192 * r / h)
  let C₀ := (2 * M * latticeExpSum a * Real.exp (4 * r)) * (1 + 24 / h)
  have hC₀ : 0 < C₀ := by
    have hsa := latticeExpSum_pos ha
    dsimp only [C₀]
    positivity
  let A := max (diagonalConstant h a C₀ 3) (diagonalConstant h a C₀ 5)
  have hA := (diagonalConstant_pos hh ha hC₀ 3).trans_le (le_max_left
    (diagonalConstant h a C₀ 3) (diagonalConstant h a C₀ 5))
  refine ⟨ε, A, hε, hA, max 1 (max Lgrid (max Lschur Lrate)), ?_⟩
  intro L hL
  have hLp : 0 < L := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hL)
  have hL' : max Lgrid (max Lschur Lrate) ≤ L := (le_max_right _ _).trans hL
  have hlgrid : Lgrid ≤ L := (le_max_left _ _).trans hL'
  have hls : Lschur ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL')
  have hlr : Lrate ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL')
  have hLh : 8 * r / (L : ℝ) ≤ h / 24 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hLp)]
    have h := (div_le_iff₀ hh).mp (hLrate.trans (Nat.cast_le.mpr hlr))
    linarith only [h]
  let B := 1 + max (lowerConstant h a C₀ L W₃ 3) (lowerConstant h a C₀ L W₅ 5)
  have hb₃ : lowerConstant h a C₀ L W₃ 3 ≤ B :=
    (le_max_left _ _).trans (le_add_of_nonneg_left (show 0 ≤ (1 : ℝ) by norm_num))
  have hb₅ : lowerConstant h a C₀ L W₅ 5 ≤ B :=
    (le_max_right _ _).trans (le_add_of_nonneg_left (show 0 ≤ (1 : ℝ) by norm_num))
  have hB : 0 < B := by
    have hz := (lowerConstant_nonneg hh ha hC₀ hW₃ 3).trans (le_max_left
      (lowerConstant h a C₀ L W₃ 3) (lowerConstant h a C₀ L W₅ 5))
    dsimp only [B]
    positivity
  refine ⟨B, hB, ?_⟩
  intro g κ C hκ hC
  have hg := (hgrid L hlgrid).1
  have hsκ := scalar_summable hh.le hκ
  obtain ⟨C', hC', _, _, _, _, _, hp⟩ := (hs L hls).1 κ hκ
  have hCC' := covariance_unique hg hsκ hC hC'
  rw [← hCC'] at hp
  have hv (x Y : Lattice) : |g.pred C x Y| ≤ M * Real.exp (-r * euclNorm (g.index x - Y)) :=
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ =>
      abs_nonneg _))).trans (hp x Y)
  have hd (x Y : Lattice) (j : Fin 2) : |g.pred C (x + unitStep j) Y - g.pred C x Y| ≤
      M / L * Real.exp (-r * euclNorm (g.index x - Y)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr hLp)]
    have hs₁ : |g.pred C (x + unitStep j) Y - g.pred C x Y| ≤
        ∑ a, |g.pred C (x + unitStep a) Y - g.pred C x Y| :=
      Finset.single_le_sum (f := fun i : Fin 2 => |g.pred C (x + unitStep i) Y - g.pred C x Y|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hs₁ (Nat.cast_nonneg L)).trans
      ((le_add_of_nonneg_left (abs_nonneg (g.pred C x Y))).trans (hp x Y))
  have rows {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {P : Periods X} {Q : Periods Y}
      (hP : P.IsCoarse g Q) :
      RowEstimate P.dist Q.dist (P.blockOf g Q) (foldKernel P.lift Q.proj (g.pred C)) h a C₀ L :=
    row_estimate hLp hP hr hM hh hLh (prediction_translate hg hsκ hC) hv hd
  have predict {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X]
      (P : Periods X) (Q : Periods Y) (hP : P.IsCoarse g Q)
      (T : DriftTensors d X) (m : ℕ) (hm : m = 4 ∨ m = 6)
      (hW : HasDriftWardAt T (m - 1)) (hN : driftTensorNorm P.dist h (T.entry m) ≠ ∞)
      (hS : ∀ J w (σ : Equiv.Perm (Fin m)), T.entry m (J ∘ σ) (w ∘ σ) = T.entry m J w) :
      let N j := driftTensorNorm P.dist h (T.entry j)
      driftTensorNorm Q.dist (a / 4)
        (driftTensorPrediction (foldKernel P.lift Q.proj (g.pred C)) (T.entry m)) ≤
          ENNReal.ofReal (A / (L : ℝ) ^ (m - 3)) * N m +
            ENNReal.ofReal B * (N 2 + if m = 6 then N 4 else 0) := by
    rcases hm with rfl | rfl
    · exact estimate_norm hLp P Q hP hh ha hC₀ hA hB hW₃ (rows hP) (n := 2) (Or.inl rfl)
        (le_max_left _ _) hb₃ T hW hS hN (hw₃ P.dist hh.le T)
    · exact estimate_norm hLp P Q hP hh ha hC₀ hA hB hW₅ (rows hP) (n := 4) (Or.inr rfl)
        (le_max_right _ _) hb₅ T hW hS hN (hw₅ P.dist hh.le T)
  have hp0 := rows (plane_coarse φ L)
  rw [fold_plane] at hp0
  constructor
  · intro T m hm hW hT hS
    have hN : driftTensorNorm Periods.plane.dist h (T.entry m) ≠ ∞ := by
      simpa only [plane_dist_eq] using hT.1.ne
    refine ⟨?_, ?_⟩
    · rcases hm with rfl | rfl
      · exact summable_all_directions hLp hh ha hC₀ hp0 (k := 3) (by omega) hT
      · exact summable_all_directions hLp hh ha hC₀ hp0 (k := 5) (by omega) hT
    · simpa only [plane_dist_eq, fold_plane] using
        predict Periods.plane Periods.plane (plane_coarse φ L) T m hm hW hN hS
  · intro X Y _ _ _ _ _ _ P Q hP T m hm hW hT hS
    exact predict P Q hP T m hm hW (norm_ne_top_of_finite P.dist h hT) hS

end SigmaModel

