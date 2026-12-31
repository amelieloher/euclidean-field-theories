module

public import SigmaModel.Statements.Obs.Loads
import SigmaModel.Proofs.Obs.Loads.Walk

/-!
# LoadSize (L1047, L1053–L1054)

Sampling a witnessing walk every `M` steps gives a cover by radius-`2M` balls.
Each ball is an image of an integer square, and the walk bounds the diameter.
-/

public section

namespace SigmaModel

open ObsLoads

namespace ObsLoads

variable {G : Type} [AddCommGroup G] {T : Periods G}

theorem sample_near {c : ℕ → G} (hc : ∀ i, T.graphDist (c i) (c (i + 1)) ≤ 1)
    {d : ℕ} (hd : 0 < d) (i : ℕ) :
    T.graphDist (c (d * (i / d))) (c i) ≤ d := by
  have h := Nat.div_add_mod i d
  have hrem := Nat.mod_lt i hd
  have hle : d * (i / d) ≤ i := by omega
  have hd' := graphDist_along_le T hc hle
  simp only [one_mul] at hd'
  omega

theorem card_lattice_box (r : ℕ) :
    (Finset.Icc (fun _ : Fin 2 => -(r : ℤ)) (fun _ => (r : ℤ))).card = (2 * r + 1) ^ 2 := by
  rw [Pi.card_Icc, Fin.prod_univ_two]
  simp only [Int.card_Icc]
  have h : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
  rw [h, pow_two]

end ObsLoads

private theorem stepNorm_mem_box {z : Lattice} {r : ℕ} (hz : stepNorm z ≤ r) :
    z ∈ Finset.Icc (fun _ : Fin 2 => -(r : ℤ)) (fun _ => (r : ℤ)) := by
  rw [Finset.mem_Icc]
  simp only [stepNorm] at hz
  change (∀ i, -(r : ℤ) ≤ z i) ∧ (∀ i, z i ≤ (r : ℤ))
  have h (i : Fin 2) : (z i).natAbs ≤ r := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> omega
  exact ⟨fun i => by have := h i; omega, fun i => by have := h i; omega⟩

private theorem card_sample_cover {G : Type} [AddCommGroup G] (T : Periods G)
    {M h : ℕ} (hM : 1 ≤ M) (P : Finset G) (hp : T.HasLoad M P h) :
    P.card ≤ (h + 1) * (4 * M + 1) ^ 2 := by
  classical
  obtain ⟨c, hc, hcov⟩ := hp
  let box := Finset.Icc (fun _ : Fin 2 => -((2 * M : ℕ) : ℤ))
    (fun _ => ((2 * M : ℕ) : ℤ))
  let ball k := box.image (fun z => c (M * k) + T.proj z)
  have hsub : P ⊆ (Finset.range (h + 1)).biUnion ball := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := hcov x hx
    have hdiv : i / M ≤ h := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hM).mpr
      rw [Nat.succ_mul, Nat.mul_comm h M]
      omega
    refine Finset.mem_biUnion.mpr ⟨i / M, Finset.mem_range.mpr (by omega), ?_⟩
    obtain ⟨z, hz, hn⟩ := graphDist_witness T (c (M * (i / M))) x
    refine Finset.mem_image.mpr ⟨z, ?_, by rw [hz]; abel⟩
    apply stepNorm_mem_box
    rw [hn]
    have hd := sample_near hc hM i
    have ht := graphDist_triangle T (c (M * (i / M))) (c i) x
    rw [graphDist_symm T (c i) x] at ht
    omega
  refine (Finset.card_le_card hsub).trans ?_
  have hb (k : ℕ) : (ball k).card ≤ (4 * M + 1) ^ 2 := by
    refine (Finset.card_image_le).trans ?_
    change (Finset.Icc (fun _ : Fin 2 => -(↑(2 * M) : ℤ))
      (fun _ => (↑(2 * M) : ℤ))).card ≤ _
    rw [card_lattice_box, ← Nat.mul_assoc]
  simpa only [Finset.card_range] using
    (Finset.card_biUnion_le_card_mul (Finset.range (h + 1)) ball _ (fun k _ => hb k))

private theorem diameter_le {G : Type} [AddCommGroup G] (T : Periods G)
    {M h : ℕ} {P : Finset G} (hp : T.HasLoad M P h) {x y : G} (hx : x ∈ P) (hy : y ∈ P) :
    T.graphDist x y ≤ M * h + 2 * M := by
  obtain ⟨c, hc, hcov⟩ := hp
  obtain ⟨i, hi, hix⟩ := hcov x hx
  obtain ⟨j, hj, hjy⟩ := hcov y hy
  have hd : T.graphDist (c i) (c j) ≤ M * h := by
    rcases le_total i j with hij | hji
    · simpa only [one_mul] using (graphDist_along_le T hc hij).trans (by omega)
    · rw [graphDist_symm T (c i)]
      simpa only [one_mul] using (graphDist_along_le T hc hji).trans (by omega)
  have h₁ := graphDist_triangle T x (c i) y
  have h₂ := graphDist_triangle T (c i) (c j) y
  rw [graphDist_symm T (c j) y] at h₂
  omega

theorem LoadSize.proof : LoadSize.Stmt := by
  refine ⟨50, by norm_num, fun G _ T M P hM => ?_⟩
  obtain ⟨hh, hp⟩ := load_eligible (T := T) hM P
  refine ⟨hh, hp, fun _ => load_min, ?_, fun x hx y hy => ?_⟩
  · have hc := card_sample_cover T hM P hp
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hh' : (1 : ℝ) ≤ T.load M P := by exact_mod_cast hh
    calc
      (P.card : ℝ) ≤ ((T.load M P : ℝ) + 1) * (4 * (M : ℝ) + 1) ^ 2 := by exact_mod_cast hc
      _ ≤ (2 * (T.load M P : ℝ)) * (5 * (M : ℝ)) ^ 2 := by
        gcongr <;> linarith
      _ = _ := by ring
  · have hd := diameter_le T hp hx hy
    have hh' : (1 : ℝ) ≤ T.load M P := by exact_mod_cast hh
    have hM' : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have hd' : (T.graphDist x y : ℝ) ≤ M * T.load M P + 2 * M := by exact_mod_cast hd
    nlinarith [mul_nonneg hM' (sub_nonneg.mpr hh')]

end SigmaModel
