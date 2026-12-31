module

public import SigmaModel.Statements.FieldLimit.Observed
public import SigmaModel.Proofs.FieldLimit.ObservedSymmetry.Reflection
public import SigmaModel.Proofs.Spin.Prediction.Rows
public import SigmaModel.Proofs.Obs.Covariance.Prediction

/-! FieldAveragePred, e.field.observed (L7986–L7991). -/

public section

namespace SigmaModel
namespace FieldObserved

private theorem descendant_reflected {d : ℕ} (x : Fin 2 → Fin d) :
    reflected d 0 (fun i => (x i : ℕ)) =
      fun i => (((Fin.revPerm (x i) : Fin d) : ℕ) : ℤ) := by
  funext i
  have hx := (x i).isLt
  simp [reflected, Fin.revPerm, Fin.rev]
  omega

private theorem average_even {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ} {F : FormClass}
    {κ : ℕ → Lattice → ℝ} {C : ℕ → Lattice → Lattice → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) (hκ : ∀ i, IsForm F (κ i))
    (hC : ∀ i, (ordinaryGrid φ L).IsCovariance (κ i) (C i)) (k : ℕ) :
    Function.Even (fieldAveragePred (fun _ => ordinaryGrid φ L) C L k) := by
  intro v
  unfold fieldAveragePred
  congr 1
  let e : (Fin 2 → Fin (L ^ k)) ≃ (Fin 2 → Fin (L ^ k)) :=
    Equiv.piCongrRight (fun _ => Fin.revPerm)
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro x _
  change predChain (fun _ => ordinaryGrid φ L) C 0 k
    (fun i => (((Fin.revPerm (x i) : Fin (L ^ k)) : ℕ) : ℤ)) (-v) = _
  rw [← descendant_reflected]
  simpa only [zero_sub] using chain_reflected hg hκ hC 0 k 0
    (fun i => (x i : ℕ)) v

private theorem descendant_ancestor (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L)
    (k : ℕ) (x : Fin 2 → Fin (L ^ k)) :
    ancestor (fun _ => ordinaryGrid φ L) 0 (fun i => (x i : ℕ)) k = 0 := by
  rw [LiftBandFine.ancestor_pow φ hL]
  apply (ObsFold.mem_block (ordinaryGrid_isLawful φ (pow_pos hL _)) _).mp
  apply (ObsGrid.ordinary_mem_block φ (pow_pos hL _) _).mpr
  intro i
  exact ⟨by positivity, by exact_mod_cast (x i).isLt⟩

private theorem radius_eq (x : Lattice) : Bg.latticeRadius x = euclNorm x := by
  simp [Bg.latticeRadius, euclNorm, EuclideanSpace.norm_eq, Fin.sum_univ_two]

private theorem row_second_moment {c B : ℝ} (hc : 0 ≤ c) {f : Lattice → ℝ}
    (h : StarLe c 0 f B) (S : Finset Lattice) :
    ∑ v ∈ S, |f v| * (1 + Bg.latticeRadius v) ^ 2 ≤ B := by
  apply (Finset.sum_le_sum fun v _ => ?_).trans (h S)
  rw [radius_eq, sub_zero]
  have hr := Real.sqrt_nonneg ((v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2)
  change |f v| * (1 + euclNorm v) ^ 2 ≤
    (1 + euclNorm v) ^ 3 * Real.exp (c * euclNorm v) * |f v|
  have hR : 0 ≤ euclNorm v := hr
  calc
    _ ≤ |f v| * ((1 + euclNorm v) ^ 2 * (1 + euclNorm v)) := by
      gcongr
      exact le_mul_of_one_le_right (sq_nonneg _) (by linarith)
    _ = (1 + euclNorm v) ^ 3 * |f v| := by ring
    _ ≤ _ := by
      gcongr
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg hc hR))

private theorem average_mass {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    {C : ℕ → Lattice → Lattice → ℝ} (k : ℕ)
    (h : ∀ x, HasSum (predChain (fun _ => ordinaryGrid φ L) C 0 k x) 1) :
    HasSum (fieldAveragePred (fun _ => ordinaryGrid φ L) C L k) 1 := by
  classical
  let d := (L : ℝ) ^ (2 * k)
  have hd : 0 < d := by dsimp [d]; positivity
  have hcount : (Fintype.card (Fin 2 → Fin (L ^ k)) : ℝ) = d := by
    simp [d, ← pow_mul, Nat.mul_comm k 2]
  have hs := hasSum_sum (s := (Finset.univ : Finset (Fin 2 → Fin (L ^ k))))
    (fun x _ => h (fun i => (x i : ℕ)))
  have hm := hs.mul_left d⁻¹
  change HasSum (fun v => d⁻¹ * ∑ x : Fin 2 → Fin (L ^ k),
    predChain (fun _ => ordinaryGrid φ L) C 0 k (fun i => (x i : ℕ)) v) 1
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, hcount, inv_mul_cancel₀ hd.ne'] using hm

private theorem average_bound {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    {C : ℕ → Lattice → Lattice → ℝ} (k : ℕ) {c B : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : Fin 2 → Fin (L ^ k), StarLe c 0
      (predChain (fun _ => ordinaryGrid φ L) C 0 k (fun i => (x i : ℕ))) B)
    (S : Finset Lattice) :
    ∑ v ∈ S, |fieldAveragePred (fun _ => ordinaryGrid φ L) C L k v| *
      (1 + Bg.latticeRadius v) ^ 2 ≤ B := by
  classical
  let d := (L : ℝ) ^ (2 * k)
  have hd : 0 < d := by dsimp [d]; positivity
  have hcount : (Fintype.card (Fin 2 → Fin (L ^ k)) : ℝ) = d := by
    simp [d, ← pow_mul, Nat.mul_comm k 2]
  let T (x : Fin 2 → Fin (L ^ k)) (v : Lattice) :=
    predChain (fun _ => ordinaryGrid φ L) C 0 k (fun i => (x i : ℕ)) v
  let W (v : Lattice) := (1 + Bg.latticeRadius v) ^ 2
  calc
    _ ≤ ∑ v ∈ S, d⁻¹ * ((∑ x, |T x v|) * W v) := by
      apply Finset.sum_le_sum
      intro v _
      change |d⁻¹ * ∑ x, T x v| * W v ≤ _
      rw [abs_mul, abs_of_pos (inv_pos.mpr hd), mul_assoc]
      gcongr
      exact Finset.abs_sum_le_sum_abs _ _
    _ = d⁻¹ * ∑ x, ∑ v ∈ S, |T x v| * W v := by
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ d⁻¹ * ∑ _ : Fin 2 → Fin (L ^ k), B := by
      gcongr with x
      exact row_second_moment hc (h x) S
    _ = B := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcount, ← mul_assoc,
        inv_mul_cancel₀ hd.ne', one_mul]

end FieldObserved

open FieldObserved in
theorem FieldAveragePred.proof : FieldAveragePred.Stmt := by
  intro φ _ F A
  obtain ⟨c, B, N, hc, hB, _, hrows⟩ := TraceRows.proof A F
  obtain ⟨a, M, N', ha, hM, hpred⟩ := Prediction.proof A F
  refine ⟨max N N', ?_⟩
  intro L hL hN
  dsimp only
  intro hg
  refine ⟨B, hB, ?_⟩
  intro κ C hκ hC k
  have hL' : 0 < L := by omega
  let g := fun _ : ℕ => ordinaryGrid φ L
  have hAbs (i : ℕ) : ObsFold.AbsBound ((g i).pred (C i)) := by
    rw [ObsFold.pred_eq hg.lawful]
    exact ((ObsFold.cov_abs (hC.cov i)).mul (ObsFold.avg_abs hg).transpose).2
  have hm (i : ℕ) (x : Lattice) : HasSum ((g i).pred (C i) x) 1 :=
    (hpred (g i) hg ((le_max_right _ _).trans hN) (κ i) (C i) (hκ i) (hC.cov i)).2.1 x
  have hm' := (SpinPredictionBounds.chain_abs_mass hAbs hm 0 k).2
  have hr (x : Fin 2 → Fin (L ^ k)) : StarLe c 0
      (predChain g C 0 k (fun i => (x i : ℕ))) B := by
    have hh := hrows g κ C (fun i => ⟨hg, (le_max_left _ _).trans hN, hκ i⟩) hC
      0 k (fun i => (x i : ℕ))
    rw [descendant_ancestor φ hL' k x] at hh
    exact hh
  refine ⟨average_even hg hκ hC.cov k, average_mass hL' k hm', ?_, ?_⟩
  · exact summable_of_sum_le (fun v => by positivity) (average_bound hL' k hc.le hr)
  · exact Real.tsum_le_of_sum_le (fun v => by positivity) (average_bound hL' k hc.le hr)

end SigmaModel

