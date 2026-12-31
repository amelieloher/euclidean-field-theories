module

public import SigmaModel.Proofs.Exp.PolynomialTerms.Geometry
public import SigmaModel.Proofs.Exp.MatrixTerms.Counts
public import SigmaModel.Proofs.Exp.MatrixTerms.BudgetWords
public import SigmaModel.Proofs.Exp.CentreChords.MeanLocal
public import SigmaModel.Proofs.Count.Approximation.Geometry

/-! Support sizes of low-order labels (LowAway, L2008–L2010).
The two range bounds and the buffer are measured in fine units before passing to blocks. -/

public section

namespace SigmaModel.Away

open Classical ObsLoads ExpPolynomialTerms ExpMatrixTerms
open LocSiteSums (polyRadius)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

/-- A raw label whose support is too large for the low-order overlap argument. -/
@[expose] def longLabel (l : StepLabel G G') : Prop :=
  ∃ x ∈ X.supp l, ∃ y ∈ X.supp l, (X.M' : ℝ)/2 < X.T'.graphDist x y

theorem longLabel_term (κ κ' : TermKind) (o : G') (P : Finset G') (r r' : Fin 3) :
    longLabel X (.term κ o P r) ↔ longLabel X (.term κ' o P r') := by
  rfl

private theorem label_radius (κ : TermKind) (o : G') (P : Finset G') (r : Fin 3)
    (h : ∀ z ∈ P, (X.T'.graphDist o z : ℝ) ≤ 4 + 128 * X.M / X.g.side)
    (hside : (2000 : ℝ) ≤ X.g.side) (hM : (200 : ℝ) ≤ X.M')
    (hMM : (X.M : ℝ) ≤ 2 * X.M') :
    ¬ longLabel X (.term κ o P r) := by
  have hs : 0 < (X.g.side : ℝ) := by linarith
  have hnear (x : G') (hx : x ∈ X.supp (.term κ o P r)) :
      (X.T'.graphDist o x : ℝ) ≤ 10 + 168 * X.M / X.g.side := by
    have hwide : x ∈ wide X.g X.T' X.M 20 (insert o P) := by
      simpa [StepOn.supp, StepLabel.IsMark, StepOn.place] using hx
    clear hx
    obtain ⟨z,hz,hzx⟩ := mem_wide_distance hwide
    have hzo : (X.T'.graphDist o z : ℝ) ≤ 4 + 128*X.M/X.g.side := by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rw [graphDist_self, Nat.cast_zero]
        positivity
      · exact h z hz
    have ht : (X.T'.graphDist o x : ℝ) ≤ X.T'.graphDist o z + X.T'.graphDist z x := by
      exact_mod_cast graphDist_triangle X.T' o z x
    linarith [show (20 * (X.M : ℝ) / X.g.side) * 2 =
      40 * X.M / X.g.side by ring, show 128 * (X.M : ℝ) / X.g.side +
      40 * X.M / X.g.side = 168 * X.M / X.g.side by ring]
  have hcost : 168 * (X.M : ℝ) / X.g.side ≤ (X.M' : ℝ)/5 := by
    apply (div_le_iff₀ hs).mpr
    nlinarith [mul_le_mul_of_nonneg_right hside (Nat.cast_nonneg (α := ℝ) X.M'),
      mul_le_mul_of_nonneg_left hMM (by norm_num : (0 : ℝ) ≤ 168)]
  rintro ⟨x,hx,y,hy,hxy⟩
  have ht := graphDist_triangle X.T' x o y
  have ht' : (X.T'.graphDist x y : ℝ) ≤ X.T'.graphDist o x + X.T'.graphDist o y := by
    rw [graphDist_symm X.T' o x]
    exact_mod_cast ht
  -- The buffer contributes at most 40 M/L and each old graph at most 128 M/L.
  nlinarith [hnear x hx,hnear y hy]
  
theorem loc_short (o : G') (r : Fin 3) (hside : (2000 : ℝ) ≤ X.g.side)
    (hM : (200 : ℝ) ≤ X.M') (hMM : (X.M : ℝ) ≤ 2 * X.M') :
    ¬ longLabel X (.term .loc o ∅ r) := by
  exact label_radius X .loc o ∅ r (by simp) hside hM hMM

/-- Every polynomial displacement with radius at most M has a short output support. -/
theorem poly_short (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hside : (2000 : ℝ) ≤ X.g.side) (hM : (200 : ℝ) ≤ X.M')
    (hMM : (X.M : ℝ) ≤ 2 * X.M') {h : ℕ}
    (r : Fin h → Site 0 0 × Site 0 0) (x : G) (hr : polyRadius r ≤ X.M)
    (j : Fin 2) (k : Fin 3) :
    ¬ longLabel X (.term (.poly j) (key X r x).1 (key X r x).2 k) := by
  apply label_radius X _ _ _ _ ?_ hside hM hMM
  intro z hz
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
  have hd := CountApprox.connected_graphDist_lt_card X.T
    (poly_sites_conn X r x) (anchor_mem X r x) hy
  have hD : (X.T.graphDist x y : ℝ) ≤ 32 * X.M := by
    exact_mod_cast hd.le.trans ((poly_sites_card X r x).trans (Nat.mul_le_mul_left _ hr))
  refine (block_dist_le X.T hg hc x y).trans ?_
  have hs : 0 ≤ (X.g.side : ℝ) := by positivity
  have hh := div_le_div_of_nonneg_right hD hs
  calc
    _ ≤ 4*(1+(32*(X.M : ℝ))/X.g.side) := by linarith
    _ = _ := by ring

private theorem path_dist {D : ℕ} (k : ℕ) (v : Fin (k+1) → G)
    (hv : ∀ i : Fin k, X.T.graphDist (v i.castSucc) (v i.succ) ≤ D) :
    ∀ i, X.T.graphDist (v 0) (v i) ≤ i.val * D := by
  induction k with
  | zero =>
    intro i
    rw [Fin.eq_zero i, graphDist_self]
    simp
  | succ k ih =>
    have H := ih (fun i => v i.castSucc) (fun i => hv i.castSucc)
    intro i
    by_cases hi : i.val < k+1
    · let j : Fin (k+1) := ⟨i.val,hi⟩
      have he : j.castSucc = i := Fin.ext rfl
      simpa only [he, Fin.castSucc_zero] using H j
    · have he : i = Fin.last (k+1) := Fin.ext (by simp; omega)
      subst i
      have ht := graphDist_triangle X.T (v 0) (v (Fin.last k).castSucc)
        (v (Fin.last (k+1)))
      have hh := H (Fin.last k)
      have hstep := hv (Fin.last k)
      change X.T.graphDist (v (Fin.last k).castSucc) (v (Fin.last (k+1))) ≤ D at hstep
      simp only [Fin.castSucc_zero, Fin.val_last, Nat.succ_mul] at hh ⊢
      omega

theorem walk_short (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hside : (2000 : ℝ) ≤ X.g.side) (hM : (200 : ℝ) ≤ X.M')
    (hMM : (X.M : ℝ) ≤ 2 * X.M') {k : ℕ} (hk : k ≤ 5)
    {o : G'} {P : Finset G'} (j : Fin 3) (r : Fin 3)
    (h : walkCount X k o P ≠ 0) :
    ¬ longLabel X (.term (.mat j) o P r) := by
  obtain ⟨v,ho,hP,hv⟩ := walkCount_witness X h
  apply label_radius X _ _ _ _ ?_ hside hM hMM
  intro z hz
  rw [← hP] at hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
  rw [← ho]
  have hv' (i : Fin k) : X.T.graphDist (v i.castSucc) (v i.succ) ≤ 2*X.range := by
    obtain ⟨a,ha,hd⟩ := ObsTorus.exists_shortest X.T (v i.castSucc) (v i.succ)
    have hf := graphDist_le X.T ha
    have hh := norm_le_two_eucl a
    rw [hd] at hh
    have hf' : (X.T.graphDist (v i.castSucc) (v i.succ) : ℝ) ≤ stepNorm a := by
      exact_mod_cast hf
    exact_mod_cast (show (X.T.graphDist (v i.castSucc) (v i.succ) : ℝ) ≤
      2*X.range by linarith [hf', hv i])
  have hD := path_dist X k (fun i => (v i : G)) hv' i
  have hf : X.T.graphDist (v 0) (v i) ≤ 10*X.M := by
    have hRange : X.range ≤ X.M := Nat.div_le_self _ _
    exact hD.trans (by
      have hi : i.val ≤ 5 := by omega
      calc
        _ ≤ 5 * (2 * X.range) := Nat.mul_le_mul_right _ hi
        _ ≤ 10*X.M := by omega)
  refine (block_dist_le X.T hg hc (v 0) (v i)).trans ?_
  have hh := div_le_div_of_nonneg_right (show (X.T.graphDist (v 0) (v i) : ℝ) ≤
    10*X.M by exact_mod_cast hf) (show 0 ≤ (X.g.side : ℝ) by positivity)
  have hh' := div_le_div_of_nonneg_right
    (show 10*(X.M : ℝ) ≤ 32*X.M by linarith [Nat.cast_nonneg (α := ℝ) X.M])
    (show 0 ≤ (X.g.side : ℝ) by positivity)
  calc
    _ ≤ 4*(1+(32*(X.M : ℝ))/X.g.side) := by linarith
    _ = _ := by ring

end SigmaModel.Away
