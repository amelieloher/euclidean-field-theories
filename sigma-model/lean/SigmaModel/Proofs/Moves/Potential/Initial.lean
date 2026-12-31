module

public import SigmaModel.Statements.Moves.Count
public import SigmaModel.Proofs.Moves.Potential.Geometry
public import SigmaModel.Proofs.Moves.Potential.Weights

/-! # CompactInitialMoveCount (P2:L1600–1604)

The bond energies are grouped by positive base point. A weighted finite energy
decreases at every move, and the total decrease bounds the visits to a centre.
-/

public section

namespace SigmaModel

open Compact MovePotential Bg.PathGeometry

namespace MovePotential

private noncomputable def siteEnergy {R n : ℕ} (q : Config (Site R R) n)
    (z : Site R R) : ℝ := ∑ i : Fin 2, bondEnergy 1 q z i

private theorem siteEnergy_bounds {R n : ℕ} (q : Config (Site R R) n) (z : Site R R) :
    0 ≤ siteEnergy q z ∧ siteEnergy q z ≤ 4 := by
  have hb (i : Fin 2) : 0 ≤ bondEnergy 1 q z i ∧ bondEnergy 1 q z i ≤ 2 := by
    have hn := norm_sub_le (q z : Amb n) (q (z + step R R i) : Amb n)
    have h₁ : ‖(q z : Amb n)‖ = 1 := by simp
    have h₂ : ‖(q (z + step R R i) : Amb n)‖ = 1 := by simp
    rw [h₁, h₂] at hn
    unfold bondEnergy
    constructor
    · positivity
    · nlinarith [norm_nonneg ((q z : Amb n) - (q (z + step R R i) : Amb n))]
  refine ⟨Finset.sum_nonneg fun i _ => (hb i).1, ?_⟩
  calc
    _ ≤ ∑ _i : Fin 2, (2 : ℝ) := Finset.sum_le_sum fun i _ => (hb i).2
    _ = 4 := by norm_num

private theorem sum_siteEnergy {R n : ℕ} [NeZero R] (q : Config (Site R R) n) :
    ∑ z, siteEnergy q z = torusEnergy 1 q := by
  unfold siteEnergy torusEnergy energyOn
  rw [Finset.sum_comm]
  simp only [bondsMeeting_univ]

private theorem siteEnergy_agrees {R n k : ℕ} (y : Site R R)
    (q q' : Config (Site R R) n) (h : ∀ z ∉ ball y k, q' z = q z)
    (z : Site R R) (hz : z ∉ ball y (2 * k + 1)) :
    siteEnergy q' z = siteEnergy q z := by
  unfold siteEnergy
  apply Finset.sum_congr rfl
  intro i _
  have hbase : z ∉ ball y k := fun hm =>
    hz (mem_ball_of_dist ((ball_dist hm).trans (by omega)))
  have htip : z + step R R i ∉ ball y k := by
    intro hm
    have hd := ball_dist hm
    have hs : siteDist z (z + step R R i) ≤ 1 := dist_step_le (z, i)
    exact hz (mem_ball_of_dist ((dist_triangle z (z + step R R i) y).trans (by omega)))
  simp only [bondEnergy, h z hbase, h _ htip]

private noncomputable def initialPotential {R n : ℕ} [NeZero R] (v : ℝ)
    (x : Site R R) (q : Config (Site R R) n) : ℝ :=
  ∑ z, Real.exp (-v * siteDist z x) * siteEnergy q z

private theorem initialPotential_bounds {R n : ℕ} [NeZero R] (v B : ℝ)
    (x : Site R R) (q : Config (Site R R) n)
    (hB : ∑ z, Real.exp (-v * siteDist z x) ≤ B) :
    0 ≤ initialPotential v x q ∧ initialPotential v x q ≤ 4 * B := by
  refine ⟨Finset.sum_nonneg (fun z _ =>
    mul_nonneg (Real.exp_nonneg _) (siteEnergy_bounds q z).1), ?_⟩
  calc
    _ ≤ ∑ z, Real.exp (-v * siteDist z x) * 4 := by
      exact Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (siteEnergy_bounds q z).2 (Real.exp_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; linarith

private theorem initialPotential_drop {R n : ℕ} [NeZero R] (k : ℕ)
    {v ε c₀ : ℝ} (hv : 0 ≤ v) (he : Real.exp (v * (2 * (2 * k + 1) : ℕ)) - 1 ≤ ε)
    (hbudget : ((2 * (2 * k + 1) + 1 : ℕ) : ℝ) ^ 2 * (ε * 4) ≤ c₀ / 2)
    (x y : Site R R) (q q' : Config (Site R R) n)
    (hdrop : torusEnergy 1 q' - torusEnergy 1 q ≤ -c₀)
    (hsupp : ∀ z ∉ ball y k, q' z = q z) :
    initialPotential v x q' - initialPotential v x q ≤
      -(c₀ / 2) * Real.exp (-v * siteDist y x) := by
  let A := ball y (2 * k + 1)
  let f := fun z => siteEnergy q' z - siteEnergy q z
  have hε : 0 ≤ ε := (sub_nonneg.mpr (Real.one_le_exp (by positivity))).trans he
  have h := weighted_increment x y (2 * (2 * k + 1)) A f hv he
    (fun _ hz => ball_dist hz) (fun z hz => sub_eq_zero.mpr (siteEnergy_agrees y q q' hsupp z hz))
    (M := 4) (fun z _ => abs_le.mpr
      ⟨by linarith [(siteEnergy_bounds q' z).1, (siteEnergy_bounds q z).2],
       by linarith [(siteEnergy_bounds q' z).2, (siteEnergy_bounds q z).1]⟩)
  have hcard : (A.card : ℝ) ≤ ((2 * (2 * k + 1) + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast ball_card_bound y (2 * k + 1)
  have hb := (mul_le_mul_of_nonneg_right hcard (show 0 ≤ ε * 4 by positivity)).trans hbudget
  simp only [f, Finset.sum_sub_distrib, mul_sub, sum_siteEnergy] at h
  have ht : Real.exp (v * siteDist y x) *
      (initialPotential v x q' - initialPotential v x q) ≤ -(c₀ / 2) := by
    unfold initialPotential
    linarith
  have hm := mul_le_mul_of_nonneg_left ht (Real.exp_nonneg (-v * siteDist y x))
  rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul] at hm
  simpa only [neg_mul, mul_comm (Real.exp (-(v * siteDist y x)))] using hm

private theorem initial_count_of_drop {R n : ℕ} [NeZero R] {v B c₀ : ℝ}
    (hc₀ : 0 < c₀) (x : Site R R) (h : ℕ) (q : Fin (h + 1) → Config (Site R R) n)
    (y : Fin h → Site R R) (hB : ∑ z, Real.exp (-v * siteDist z x) ≤ B)
    (hd : ∀ i : Fin h, initialPotential v x (q i.succ) -
      initialPotential v x (q i.castSucc) ≤ -(c₀ / 2) * Real.exp (-v * siteDist (y i) x)) :
    ((Finset.univ.filter fun i => y i = x).card : ℝ) ≤ 8 * B / c₀ := by
  let P := fun i => initialPotential v x (q i)
  have ht (i : Fin h) :
      (if y i = x then c₀ / 2 else 0) ≤ P i.castSucc - P i.succ := by
    have hh := hd i
    by_cases he : y i = x
    · simp [he, siteDist] at hh
      simp only [he, ite_true, P]
      linarith
    · simp only [he, ite_false, P]
      have hp : 0 ≤ (c₀ / 2) * Real.exp (-v * siteDist (y i) x) := by positivity
      linarith
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => ht i)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib] at hs
  have heq : (∑ i : Fin h, P i.castSucc) - (∑ i : Fin h, P i.succ) =
      P 0 - P (Fin.last h) := by
    have h₁ := Fin.sum_univ_succ P
    have h₂ := Fin.sum_univ_castSucc P
    linarith
  rw [heq] at hs
  have h₁ := (initialPotential_bounds v B x (q 0) hB).2
  have h₂ := (initialPotential_bounds v B x (q (Fin.last h)) hB).1
  apply (le_div_iff₀ hc₀).2
  dsimp [P] at hs
  linarith

end MovePotential

theorem CompactInitialMoveCount.proof : CompactInitialMoveCount.Stmt := by
  intro n _ k c₀ hc₀
  let M : ℝ := ((2 * (2 * k + 1) + 1 : ℕ) : ℝ) ^ 2
  have hM : 0 < M := by dsimp [M]; positivity
  let ε := c₀ / (8 * M)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨v, hv, he⟩ := exists_small_rate (2 * (2 * k + 1)) hε
  obtain ⟨B, _, hB⟩ := exponential_mass hv
  refine ⟨⌈8 * B / c₀⌉₊, ?_⟩
  intro R _ _ h q y hmove x
  have hb : M * (ε * 4) ≤ c₀ / 2 := by
    dsimp [ε]
    have hne : M ≠ 0 := hM.ne'
    rw [show M * (c₀ / (8 * M) * 4) = c₀ / 2 by field_simp; ring]
  have hc := initial_count_of_drop hc₀ x h q y (hB R x)
    (fun i => initialPotential_drop k hv.le he hb x (y i) _ _ (hmove i).1 (hmove i).2)
  exact_mod_cast hc.trans (Nat.le_ceil _)

end SigmaModel
