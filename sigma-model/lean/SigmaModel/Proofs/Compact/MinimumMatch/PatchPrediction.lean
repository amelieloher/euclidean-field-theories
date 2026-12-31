module

public import SigmaModel.Proofs.Compact.MinimumMatch.FineNeighbourhood
public import SigmaModel.Proofs.Compact.MinimumMatch.PredictionRows
public import SigmaModel.Proofs.Compact.MinimumMatch.RowMatch

/-!
# Transfer the prediction through the normal equations, P2:L1068.
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact Finset

/-- Finite set of fine labels whose parent is in the block patch. -/
@[expose] def finePatchSet (g : Grid) (o : g.Y) (r : ℕ) : Finset g.X :=
  univ.filter fun x => g.index x ∈ neighbourhood ({o} : Finset g.Y) r

@[expose] def finePatchSetEquiv (g : Grid) (o : g.Y) (r : ℕ) :
    finePatchSet g o r ≃ FinePatch g o r :=
  ⟨fun x => ⟨x.val, (mem_filter.mp x.property).2⟩,
    fun x => ⟨x.val, mem_filter.mpr ⟨mem_univ _, x.property⟩⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- A uniform exponential mass gives a uniform exponential bound on the
cardinality of a graph ball. -/
theorem graph_ball_card_exp {R : ℕ} [NeZero R] (x : Site R R)
    {c B : ℝ} (hc : 0 ≤ c) (hMass : ∑ y, Real.exp (-c * siteDist x y) ≤ B) (r : ℕ) :
    ((univ.filter fun y => siteDist x y ≤ r).card : ℝ) ≤ B * Real.exp (c * r) := by
  let P := univ.filter fun y => siteDist x y ≤ r
  have hp : (P.card : ℝ) * Real.exp (-c * r) ≤ B := by
    calc
      _ = ∑ y ∈ P, Real.exp (-c * r) := by simp [nsmul_eq_mul]
      _ ≤ ∑ y ∈ P, Real.exp (-c * siteDist x y) := by
        refine sum_le_sum fun y hy => Real.exp_le_exp.mpr ?_
        have hd : (siteDist x y : ℝ) ≤ r := by exact_mod_cast (mem_filter.mp hy).2
        nlinarith
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => by positivity)).trans hMass
  have he := mul_le_mul_of_nonneg_right hp (Real.exp_nonneg (c * r))
  rw [mul_assoc, ← Real.exp_add] at he
  have hzero : -c * (r : ℝ) + c * r = 0 := by ring
  simpa only [hzero, Real.exp_zero, mul_one, P] using he

/-- Transfer of the prediction once precision entries have been compared on
fine balls and the block weights agree. -/
theorem patch_prediction_bound {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    {o : g.Y} {o' : g'.Y} {r s : ℕ} (hr : r + g.L ≤ s)
    (m : Match ({o} : Finset g.Y) ({o'} : Finset g'.Y) s)
    (hl : g.L = g'.L) (hf : m.sameGrid = true → g.fine = g'.fine)
    (hf' : m.sameGrid = false → g.fine ≤ g'.fine)
    (hsame : m.sameGrid = false → g'.remainder = 0)
    (hsize : 2 * (g.L * (2 * r + 1)) < g.fine)
    (φ : ℝ → ℝ) (hφ : IsBump φ)
    {n : ℕ} (K : Matrix g.X g.X ℝ) (K' : Matrix g'.X g'.X ℝ)
    (V : Config g.Y n) (V' : Config g'.Y n)
    (hV : ∀ Y : neighbourhood ({o} : Finset g.Y) s,
      siteDist o Y ≤ r → V Y = V' (m.equiv Y))
    {C₀ c₀ A c B M κ N e : ℝ}
    (hC₀ : 0 ≤ C₀) (hc₀ : 0 < c₀) (hA : 0 ≤ A) (hc : 0 < c)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hκ : 0 ≤ κ) (hN : 0 ≤ N) (he : 0 ≤ e)
    (hCA : g.C φ K * g.A φ K = 1) (hAP' : g'.A φ K' * g'.P φ K' = (g'.Q φ).transpose)
    (hCov : ∀ x y, |g.C φ K x y| ≤ C₀ * Real.exp (-c₀ * siteDist x y))
    (hAdec : ∀ x y, |g.A φ K x y| ≤ A * Real.exp (-c * siteDist x y))
    (hAdec' : ∀ x y, |g'.A φ K' x y| ≤ A * Real.exp (-c * siteDist x y))
    (hmass : ∀ x : g.X, ∑ y, Real.exp (-(c / 2) * siteDist x y) ≤ B)
    (hmass' : ∀ x : g'.X, ∑ y, Real.exp (-(c / 2) * siteDist x y) ≤ B)
    (hmassκ : ∀ x : g.X, ∑ y, Real.exp (-κ * siteDist x y) ≤ N)
    (hmass₀ : ∀ x : g.X, ∑ y, Real.exp (-(c₀ / 2) * siteDist x y) ≤ B)
    (hpred : ∀ x, ‖g'.predict φ K' V' x‖ ≤ M)
    (t t₀ u v : ℕ) (ht₀ : t₀ ≤ t) (ht : t ≤ r)
    (hu : u + 4 * (g.L + 1) ≤ g.L * (r - t))
    (hv : v + 4 * (g.L + 1) ≤ g.L * (t - t₀))
    (hKmatch : ∀ x y : FinePatch g o r, siteDist o (g.index x.val) ≤ t →
      siteDist x.val y.val ≤ u →
      |K x.val y.val -
        K' (finePatchEquiv hg hg' hr m hl hf hsame x).val
          (finePatchEquiv hg hg' hr m hl hf hsame y).val| ≤ e) :
    ∀ x : FinePatch g o r, siteDist o (g.index x.val) ≤ t₀ →
      ‖g.predict φ K V x.val -
        g'.predict φ K' V' (finePatchEquiv hg hg' hr m hl hf hsame x).val‖ ≤
        C₀ * B * (e * M * (N * Real.exp (κ * u)) +
          3 * A * M * B * Real.exp (-(c / 2) * u) +
          (A * B * M + 1) * Real.exp (-(c₀ / 2) * v)) := by
  classical
  let F := finePatchEquiv hg hg' hr m hl hf hsame
  let P := finePatchSet g o r
  let P' := finePatchSet g' o' r
  let f := (finePatchSetEquiv g o r).trans (F.trans (finePatchSetEquiv g' o' r).symm)
  let z' := g'.predict φ K' V'
  let w (y : g.X) : Amb n := if hy : y ∈ P then z' (f ⟨y, hy⟩).val else 0
  have hw (y : g.X) : ‖w y‖ ≤ M := by
    dsimp only [w]
    split
    · exact hpred _
    · simpa
  have hEq (y : g'.X) : ∑ z, g'.A φ K' y z • z' z =
      g'.Q φ (g'.index y) y • (V' (g'.index y) : Amb n) := by
    dsimp only [z', Grid.predict]
    rw [matrix_apply_comp, hAP']
    exact prediction_rhs φ V' y
  have hRHS (y : FinePatch g o r) :
      g.Q φ (g.index y.val) y.val • (V (g.index y.val) : Amb n) =
        g'.Q φ (g'.index (F y).val) (F y).val • (V' (g'.index (F y).val) : Amb n) := by
    have hq := finePatchEquiv_Q hg hg' hr m hl hf hsame φ hφ y
    dsimp only at hq
    rw [hq]
    congr 1
    have h := hV (inclNeighbourhood (by omega : r ≤ s) ⟨g.index y.val, y.property⟩)
      (by rw [Bg.PathGeometry.dist_comm]; exact (mem_single_neighbourhood _ _ _).1 y.property)
    rw [finePatchEquiv_index hg hg' hr m hl hf hsame y]
    exact congrArg Subtype.val h
  have hlocal (y : FinePatch g o r) (hy : siteDist o (g.index y.val) ≤ t) :
      ‖(∑ z, g.A φ K y.val z • w z) -
          ∑ Y, g.Q φ Y y.val • (V Y : Amb n)‖ ≤
        e * M * (N * Real.exp (κ * u)) + 3 * A * M * B * Real.exp (-(c / 2) * u) := by
    have hy' : siteDist o' (g'.index (F y).val) ≤ t := by
      rw [finePatchEquiv_index hg hg' hr m hl hf hsame y, singleton_match_dist m]
      exact hy
    have h := row_match P P' f (fun z => (siteDist y.val z : ℝ))
      (fun z => (siteDist (F y).val z : ℝ)) (r := (u : ℝ))
      (N := N * Real.exp (κ * u)) hc.le hA hM he
      (hmass y.val) (hmass' (F y).val) (g.A φ K y.val) (g'.A φ K' (F y).val)
      (hAdec y.val) (hAdec' (F y).val)
      (fun z hz => by
        apply mem_filter.mpr
        refine ⟨mem_univ _, fine_neighbourhood_in_patch g' hg' o' (F y).val z r t u ht
          (by simpa only [← hl] using hu) hy' ?_⟩
        rw [Bg.PathGeometry.dist_comm]
        exact_mod_cast hz)
      (by
        have heq : (univ.filter fun z : g.X => (siteDist y.val z : ℝ) ≤ u) =
            univ.filter fun z : g.X => siteDist y.val z ≤ u := by
          ext z
          simp
        rw [heq]
        exact graph_ball_card_exp y.val hκ (hmassκ y.val) u)
      (fun z => by
        exact_mod_cast finePatchEquiv_dist hg hg' hr m hl hf hf' hsame hsize y
          (finePatchSetEquiv g o r z))
      (fun z hz => by
        change |g.A φ K y.val z.val - g'.A φ K' (F y).val (F (finePatchSetEquiv g o r z)).val| ≤ e
        change |K y.val z.val + _ - (K' (F y).val (F (finePatchSetEquiv g o r z)).val + _)| ≤ e
        have hG := patch_gram_match hg hg' hr m hl hf hsame φ hφ y (finePatchSetEquiv g o r z)
        change ((g.Q φ).transpose * g.Q φ) y.val z.val =
          ((g'.Q φ).transpose * g'.Q φ) (F y).val (F (finePatchSetEquiv g o r z)).val at hG
        rw [hG, add_sub_add_right_eq_sub]
        exact hKmatch y (finePatchSetEquiv g o r z) hy (by exact_mod_cast hz))
      z' hpred
    rw [prediction_rhs, hRHS y, ← hEq]
    exact h
  have hglobal (y : g.X) :
      ‖(∑ z, g.A φ K y z • w z) - ∑ Y, g.Q φ Y y • (V Y : Amb n)‖ ≤ A * B * M + 1 := by
    rw [prediction_rhs]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · calc
        _ ≤ ∑ z, (A * Real.exp (-(c / 2) * siteDist y z)) * M := by
          refine norm_sum_le_of_le _ fun z _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          have h : |g.A φ K y z| ≤ A * Real.exp (-(c / 2) * siteDist y z) :=
            (hAdec y z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
            have hd : 0 ≤ (siteDist y z : ℝ) := by positivity
            nlinarith)) hA)
          exact mul_le_mul h (hw z) (norm_nonneg _) (by positivity)
        _ ≤ _ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmass y) hA) hM
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Q_nonneg hφ g _ _),
        show ‖(V (g.index y) : Amb n)‖ = 1 by simp, mul_one]
      exact Q_le_one hφ g _ _
  intro x hx
  have hloc (y : g.X) (hy : (siteDist x.val y : ℝ) ≤ v) :
      ‖(∑ z, g.A φ K y z • w z) -
        ∑ Y, g.Q φ Y y • (V Y : Amb n)‖ ≤
        e * M * (N * Real.exp (κ * u)) + 3 * A * M * B * Real.exp (-(c / 2) * u) := by
    have hyt : siteDist o (g.index y) ≤ t := by
      have h := coarse_dist_le_fine g hg x.val y
      have hL : 0 < g.L := by have := hg.2.1; omega
      have hdist : siteDist (g.index x.val) (g.index y) ≤ t - t₀ :=
        Nat.le_of_mul_le_mul_left
          (h.trans ((Nat.add_le_add_right (by exact_mod_cast hy) _).trans hv)) hL
      exact (Bg.PathGeometry.dist_triangle o (g.index x.val) (g.index y)).trans (by omega)
    have hyP : g.index y ∈ neighbourhood ({o} : Finset g.Y) r := by
      rw [mem_single_neighbourhood, Bg.PathGeometry.dist_comm]
      exact hyt.trans ht
    exact hlocal ⟨y, hyP⟩ hyt
  have h := prediction_residual_bound φ K hCA V w x.val hc₀.le hC₀
    (by positivity : 0 ≤ A * B * M + 1)
    (by positivity : 0 ≤ e * M * (N * Real.exp (κ * u)) +
      3 * A * M * B * Real.exp (-(c / 2) * u))
    (hmass₀ _) (hCov _) hglobal hloc
  have hwx : w x.val = z' (F x).val := by
    dsimp only [w, P]
    have hxP : x.val ∈ finePatchSet g o r := mem_filter.mpr ⟨mem_univ _, x.property⟩
    rw [dite_eq_left hxP]
    rfl
  rw [hwx, norm_sub_rev] at h
  exact h

end SigmaModel.CompactMinimumComparison
