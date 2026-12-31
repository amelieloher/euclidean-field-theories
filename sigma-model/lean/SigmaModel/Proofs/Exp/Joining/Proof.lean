module

public import SigmaModel.Statements.Exp.LogAssembly
import SigmaModel.Proofs.Bg.Polymer.Tree.Joining
import SigmaModel.Proofs.Bg.Polymer.Tree.GreedyTree
import SigmaModel.Proofs.Obs.Loads.LoadUnion
import SigmaModel.Proofs.Obs.Loads.LoadSize
import SigmaModel.Proofs.Obs.Loads.Distance

/-!
# JoinSets, JoinTuples and Joining (L1703–L1712)

Apply the Kotecký–Preiss tree bound with the load as the cost. A separate unit of
exponential slack absorbs the power of the sum of the loads.
-/

public section

open scoped Classical

namespace SigmaModel

open Bg.Polymer Bg.Polymer.Joining Finset

namespace ExpJoining

private theorem site_input {G Λ : Type} [AddCommGroup G] (T : Periods G) (M : ℕ)
    (s : ℝ) (supp : Λ → Finset G) (a : Λ → ℝ) (ε : ℝ)
    (ha : ∀ l, 0 ≤ a l) (hSite : SiteLe T M s supp a ε) :
    ∀ y : G, let input := fun l => if y ∈ supp l then
      Real.exp (s * T.load M (supp l)) * a l else 0
    Summable input ∧ ∑' l, input l ≤ ε := by
  intro y input
  have hnon (l : Λ) : 0 ≤ input l := by
    dsimp [input]
    split
    · exact mul_nonneg (Real.exp_pos _).le (ha l)
    · exact le_rfl
  have hsum (D : Finset Λ) : ∑ l ∈ D, input l ≤ ε := by
    dsimp [input]
    rw [← sum_filter]
    exact hSite y _ fun l hl => (mem_filter.mp hl).2
  exact ⟨summable_of_sum_le hnon hsum, Real.tsum_le_of_sum_le hnon hsum⟩

private theorem overlap_input_bound {G Λ : Type} (supp : Λ → Finset G)
    (w : Λ → ℝ) (ε : ℝ) (hw : ∀ l, 0 ≤ w l)
    (hsite : ∀ y (D : Finset Λ), ∑ l ∈ D, (if y ∈ supp l then w l else 0) ≤ ε)
    (p : Λ) (D : Finset Λ) :
    ∑ l ∈ D, (if Disjoint (supp p) (supp l) then 0 else w l) ≤
      ((supp p).card : ℝ) * ε := by
  have hnon (l : Λ) (y : G) : 0 ≤ (if y ∈ supp l then w l else 0) := by
    split
    · exact hw l
    · exact le_rfl
  calc
    _ ≤ ∑ l ∈ D, ∑ y ∈ supp p, (if y ∈ supp l then w l else 0) := by
      refine sum_le_sum fun l _ => ?_
      by_cases h : Disjoint (supp p) (supp l)
      · rw [ite_eq_left h]
        exact sum_nonneg fun y _ => hnon l y
      · obtain ⟨y, hyp, hyl⟩ := Finset.not_disjoint_iff.mp h
        rw [ite_eq_right h]
        simpa only [ite_eq_left hyl] using single_le_sum (fun z _ => hnon l z) hyp
    _ = ∑ y ∈ supp p, ∑ l ∈ D, (if y ∈ supp l then w l else 0) := sum_comm
    _ ≤ ∑ _y ∈ supp p, ε := sum_le_sum fun y _ => hsite y D
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private theorem site_kp {G Λ : Type} [AddCommGroup G] (T : Periods G) (M : ℕ)
    (supp : Λ → Finset G) (a : Λ → ℝ) {K t ε : ℝ}
    (ha : ∀ l, 0 ≤ a l) (hSite : SiteLe T M (t + 1) supp a ε)
    (hcard : ∀ l, ((supp l).card : ℝ) ≤ K * (M : ℝ) ^ 2 * T.load M (supp l))
    (hε : 0 ≤ ε) (hsmall : K * (M : ℝ) ^ 2 * ε ≤ 1) :
    let h := fun l => (T.load M (supp l) : ℝ)
    let κ := fun l => Real.exp (t * h l) * a l
    KP supp κ h := by
  intro h κ
  let w := fun l => Real.exp ((t + 1) * h l) * a l
  have hwκ (l : Λ) : κ l * Real.exp (h l) = w l := by
    dsimp [κ, w]
    rw [mul_right_comm, ← Real.exp_add, add_mul, one_mul]
  have hfin (y : G) (D : Finset Λ) :
      ∑ l ∈ D, (if y ∈ supp l then w l else 0) ≤ ε := by
    rw [← sum_filter]
    exact hSite y _ fun l hl => (mem_filter.mp hl).2
  have hw (l : Λ) : 0 ≤ w l := mul_nonneg (Real.exp_pos _).le (ha l)
  have hn (p l : Λ) : 0 ≤ (if Disjoint (supp p) (supp l) then 0 else w l) := by
    split
    · exact le_rfl
    · exact hw l
  have hb (p : Λ) (D : Finset Λ) :
      ∑ l ∈ D, (if Disjoint (supp p) (supp l) then 0 else w l) ≤ h p := by
    calc
      _ ≤ ((supp p).card : ℝ) * ε := overlap_input_bound supp w ε hw hfin p D
      _ ≤ (K * (M : ℝ) ^ 2 * h p) * ε := mul_le_mul_of_nonneg_right (hcard p) hε
      _ = (K * (M : ℝ) ^ 2 * ε) * h p := mul_right_comm _ _ _
      _ ≤ h p := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg _)
  refine ⟨fun l => mul_nonneg (Real.exp_pos _).le (ha l), fun l => Nat.cast_nonneg _,
    fun p => ?_, fun p => ?_⟩
  · simpa only [hwκ] using summable_of_sum_le (hn p) (hb p)
  · simpa only [hwκ] using Real.tsum_le_of_sum_le (hn p) (hb p)

private theorem finite_tree_bounds {G Λ : Type} [AddCommGroup G] (T : Periods G)
    (M : ℕ) (supp : Λ → Finset G) (a : Λ → ℝ) {K t ε : ℝ}
    (ha : ∀ l, 0 ≤ a l) (hSite : SiteLe T M (t + 1) supp a ε)
    (hcard : ∀ l, ((supp l).card : ℝ) ≤ K * (M : ℝ) ^ 2 * T.load M (supp l))
    (hε : 0 ≤ ε) (hsmall : K * (M : ℝ) ^ 2 * ε ≤ 1) (y : G) :
    let κ := fun l => Real.exp (t * T.load M (supp l)) * a l
    let focus := fun l => y ∈ supp l
    let compatible := fun p q => Disjoint (supp p) (supp q)
    (∀ Y, ∑ D ∈ Y, setWeight (overlapGraph supp) κ focus D ≤ ε) ∧
      ∀ Y, ∑ c ∈ Y, tupleWeight compatible κ focus c ≤ ε := by
  intro κ focus compatible
  have hKP := site_kp T M supp a ha hSite hcard hε hsmall
  obtain ⟨hsi, hbi⟩ := site_input T M (t + 1) supp a ε ha hSite y
  have hinput (l : Λ) :
      κ l * Real.exp (T.load M (supp l)) =
        Real.exp ((t + 1) * T.load M (supp l)) * a l := by
    dsimp [κ]
    rw [mul_right_comm, ← Real.exp_add, add_mul, one_mul]
  obtain ⟨⟨ht, htb⟩, ⟨hs, hsb⟩⟩ :=
    Bg.TreeJoining.proof compatible κ (fun l => T.load M (supp l))
      (fun _ _ => disjoint_comm) hKP focus (by simpa only [hinput] using hsi)
  have hbound : (∑' l, @ite ℝ (focus l) (Classical.propDecidable _)
      (κ l * Real.exp (T.load M (supp l))) 0) ≤ ε := by
    refine (le_of_eq (tsum_congr fun l => ?_)).trans hbi
    by_cases hl : y ∈ supp l <;> simp [focus, hinput, hl]
  exact ⟨fun Y =>
      (hs.sum_le_tsum Y fun D _ => setWeight_nonneg _ hKP.nonneg focus D).trans
        (hsb.trans hbound),
    fun Y =>
      (ht.sum_le_tsum Y fun c _ => tupleWeight_nonneg _ hKP.nonneg focus c).trans
        (htb.trans hbound)⟩

private theorem union_load_bounds :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ {G Λ : Type} [AddCommGroup G] (T : Periods G)
      (M : ℕ) (supp : Λ → Finset G), 1 ≤ M →
      (∀ D, connected supp D →
        (T.load M (supportUnion supp D) : ℝ) ≤
          U * ∑ l ∈ D, (T.load M (supp l) : ℝ)) ∧
      ∀ c, (tupleGraph supp c).Connected →
        (T.load M (tupleSupport supp c) : ℝ) ≤
          U * ∑ i, (T.load M (supp (c.2 i)) : ℝ) := by
  obtain ⟨U, _, hload⟩ := LoadUnion.proof 0
  have hset {G Λ : Type} [AddCommGroup G] (T : Periods G) (M : ℕ) (supp : Λ → Finset G)
      (hM : 1 ≤ M) (D : Finset Λ) (hc : connected supp D) :
      (T.load M (supportUnion supp D) : ℝ) ≤ max 1 U * ∑ l ∈ D, (T.load M (supp l) : ℝ) := by
    have hbound := hload G Λ T M supp D (supportUnion supp D) hM hc (fun y hy => by
      obtain ⟨l, hl, hyl⟩ := mem_biUnion.mp hy
      exact ⟨l, hl, y, hyl, by simp [ObsLoads.graphDist_self]⟩)
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (sum_nonneg fun l _ => Nat.cast_nonneg (T.load M (supp l))))
  refine ⟨max 1 U, le_max_left _ _, fun T M supp hM => ⟨hset T M supp hM, ?_⟩⟩
  intro c hc
  have hconn : connected (supp ∘ c.2) univ := by
    unfold connected
    rw [coe_univ]
    exact (SimpleGraph.induceUnivIso _).connected_iff.mpr hc
  exact hset T M (supp ∘ c.2) hM univ hconn

private theorem weighted_product_le {ι : Type*} (D : Finset ι) (h a : ι → ℝ)
    {s U L : ℝ} (m : ℕ) (hs : 0 ≤ s) (hL : L ≤ U * ∑ i ∈ D, h i)
    (hh : ∀ i ∈ D, 0 ≤ h i) (ha : ∀ i ∈ D, 0 ≤ a i) :
    Real.exp (s * L) * (∑ i ∈ D, h i) ^ m * (∏ i ∈ D, a i) ≤
      (m.factorial : ℝ) * ∏ i ∈ D, (Real.exp ((s * U + 1) * h i) * a i) := by
  let H := ∑ i ∈ D, h i
  have hH : 0 ≤ H := sum_nonneg hh
  have hprod : 0 ≤ ∏ i ∈ D, a i := prod_nonneg ha
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hp : H ^ m ≤ Real.exp H * m.factorial :=
    (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp H hH m)
  rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum]
  change Real.exp (s * L) * H ^ m * _ ≤ _ * (Real.exp ((s * U + 1) * H) * _)
  calc
    _ ≤ (Real.exp (s * (U * H)) * (Real.exp H * m.factorial)) * (∏ i ∈ D, a i) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (Real.exp_monotone (mul_le_mul_of_nonneg_left hL hs)) hp
          (pow_nonneg hH m) (Real.exp_pos _).le) hprod
    _ = _ := by rw [show (s * U + 1) * H = s * (U * H) + H by ring, Real.exp_add]; ring

private theorem spanning_tree_count_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : 1 ≤ spanningTreeCount G := by
  obtain ⟨H, hle, hH⟩ := hG.exists_isTree_le
  apply card_pos.mpr
  refine ⟨H.edgeFinset, mem_filter.mpr ⟨mem_powerset.mpr (SimpleGraph.edgeFinset_mono hle), ?_⟩⟩
  rwa [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]

end ExpJoining

open ExpJoining

/-- The load-weighted site estimate for connected finite sets (L1703–L1711). -/
theorem JoinSets.proof : JoinSets.Stmt := by
  obtain ⟨U, hU, hload⟩ := union_load_bounds
  obtain ⟨K, _, hsize⟩ := LoadSize.proof
  intro s hs
  have hsU : s ≤ s * U := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hU hs
  refine ⟨s * U + 1 + 1, by linarith, fun m => ?_⟩
  have hfac : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  refine ⟨max K m.factorial, hfac.trans (le_max_right _ _), ?_⟩
  intro G Λ _ T M supp a ε hM _ ha hSite hsmall y Y hY
  have hε : 0 ≤ ε := by simpa using hSite (0 : G) ∅ (by simp)
  have hsmall' : K * (M : ℝ) ^ 2 * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg (M : ℝ))) hε).trans hsmall
  let κ := fun l => Real.exp ((s * U + 1) * T.load M (supp l)) * a l
  let W := setWeight (overlapGraph supp) κ (fun l => y ∈ supp l)
  have hsum : ∑ D ∈ Y, W D ≤ ε :=
    (finite_tree_bounds T M supp a ha hSite
      (fun l => (hsize G T M (supp l) hM).2.2.2.1) hε hsmall' y).1 Y
  have hterm (D : Finset Λ) (hD : D ∈ Y) :
      Real.exp (s * T.load M (supportUnion supp D)) *
          (∑ l ∈ D, (T.load M (supp l) : ℝ)) ^ m * (∏ l ∈ D, a l) ≤ m.factorial * W D := by
    obtain ⟨hc, hy⟩ := hY D hD
    have hf : ∃ l ∈ D, y ∈ supp l := mem_biUnion.mp hy
    have hspan : (1 : ℝ) ≤ spanningTreeCount ((overlapGraph supp).induce (D : Set Λ)) := by
      exact_mod_cast spanning_tree_count_pos hc
    have hprod : 0 ≤ ∏ l ∈ D, κ l :=
      prod_nonneg fun l _ => mul_nonneg (Real.exp_pos _).le (ha l)
    unfold W setWeight
    rw [ite_eq_left hf]
    calc
      _ ≤ (m.factorial : ℝ) * ∏ l ∈ D, κ l :=
        weighted_product_le D _ a m hs ((hload T M supp hM).1 D hc)
          (fun _ _ => Nat.cast_nonneg _) (fun l _ => ha l)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hspan hprod)
        (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ D ∈ Y, (m.factorial : ℝ) * W D := sum_le_sum hterm
    _ = (m.factorial : ℝ) * ∑ D ∈ Y, W D := by rw [mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)

/-- The load-weighted site estimate for connected tuples (L1703–L1712). -/
theorem JoinTuples.proof : JoinTuples.Stmt := by
  obtain ⟨U, hU, hload⟩ := union_load_bounds
  obtain ⟨K, _, hsize⟩ := LoadSize.proof
  intro s hs
  have hsU : s ≤ s * U := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hU hs
  refine ⟨s * U + 1 + 1, by linarith, fun m => ?_⟩
  have hfac : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  refine ⟨max K m.factorial, hfac.trans (le_max_right _ _), ?_⟩
  intro G Λ _ T M supp a ε hM _ ha hSite hsmall y Y hY
  have hε : 0 ≤ ε := by simpa using hSite (0 : G) ∅ (by simp)
  have hsmall' : K * (M : ℝ) ^ 2 * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg (M : ℝ))) hε).trans hsmall
  let κ := fun l => Real.exp ((s * U + 1) * T.load M (supp l)) * a l
  let W := tupleWeight (fun p q => Disjoint (supp p) (supp q)) κ (fun l => y ∈ supp l)
  have hsum : ∑ c ∈ Y, W c ≤ ε :=
    (finite_tree_bounds T M supp a ha hSite
      (fun l => (hsize G T M (supp l) hM).2.2.2.1) hε hsmall' y).2 Y
  have hterm (c : Tuple Λ) (hc : c ∈ Y) :
      Real.exp (s * T.load M (tupleSupport supp c)) *
          (∑ i, (T.load M (supp (c.2 i)) : ℝ)) ^ m * factorialWeight c *
          |(ursell (tupleGraph supp c) : ℝ)| * (∏ i, a (c.2 i)) ≤ m.factorial * W c := by
    obtain ⟨hconn, hy⟩ := hY c hc
    have hf : ∃ i, y ∈ supp (c.2 i) := by
      simpa only [tupleSupport, mem_biUnion, mem_univ, true_and] using hy
    have hUrs : |(ursell (tupleGraph supp c) : ℝ)| ≤ spanningTreeCount (tupleGraph supp c) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast Bg.UrsellTree.proof (tupleGraph supp c)
    have hfactor : 0 ≤ factorialWeight c := by unfold factorialWeight; positivity
    let A := Real.exp (s * T.load M (tupleSupport supp c)) *
      (∑ i, (T.load M (supp (c.2 i)) : ℝ)) ^ m * (∏ i, a (c.2 i))
    have hA : 0 ≤ A :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (pow_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) _))
        (prod_nonneg fun _ _ => ha _)
    have hmajor : A ≤ (m.factorial : ℝ) * tupleProduct κ c :=
      weighted_product_le univ _ (a ∘ c.2) m hs ((hload T M supp hM).2 c hconn)
        (fun _ _ => Nat.cast_nonneg _) (fun _ _ => ha _)
    unfold W tupleWeight
    rw [ite_eq_left hf]
    change _ ≤ _ * (factorialWeight c * spanningTreeCount (tupleGraph supp c) * tupleProduct κ c)
    calc
      _ = (factorialWeight c * |(ursell (tupleGraph supp c) : ℝ)|) * A := by dsimp [A]; ring
      _ ≤ (factorialWeight c * spanningTreeCount (tupleGraph supp c)) *
          ((m.factorial : ℝ) * tupleProduct κ c) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hUrs hfactor) hmajor hA
          (mul_nonneg hfactor (Nat.cast_nonneg _))
      _ = _ := by ring
  calc
    _ ≤ ∑ c ∈ Y, (m.factorial : ℝ) * W c := sum_le_sum hterm
    _ = (m.factorial : ℝ) * ∑ c ∈ Y, W c := by rw [mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)

/-- The common load-weighted site estimate for sets and tuples (L1703–L1712). -/
theorem Joining.proof : Joining.Stmt :=
  joining JoinSets.proof JoinTuples.proof

end SigmaModel
