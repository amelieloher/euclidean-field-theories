module

public import SigmaModel.Defs.Obs.Class

/-! # Quotient geometry for the site sums (L2886–L2890, L3065–L3069)

The walk construction adapts the project's `SigmaModel/Proofs/Model/Literal/LoadAttained.lean`.
-/

public section

namespace SigmaModel.LocSiteSums

open scoped Matrix

variable {G : Type} [AddCommGroup G] (T : Periods G)

theorem graphDist_witness (x y : G) :
    ∃ z, T.proj z = y - x ∧ stepNorm z = T.graphDist x y :=
  Nat.sInf_mem (s := {m | ∃ z, T.proj z = y - x ∧ stepNorm z = m})
    ⟨_, T.lift (y - x), T.proj_lift _, rfl⟩

theorem graphDist_le_of_proj {x y : G} {z : Lattice} (hz : T.proj z = y - x) :
    T.graphDist x y ≤ stepNorm z :=
  Nat.sInf_le ⟨z, hz, rfl⟩

theorem graphDist_self (x : G) : T.graphDist x x = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa [stepNorm] using graphDist_le_of_proj T (x := x) (z := 0)
    (by simp : T.proj 0 = x - x)

theorem graphDist_comm (x y : G) : T.graphDist x y = T.graphDist y x := by
  have h (a b : G) : T.graphDist a b ≤ T.graphDist b a := by
    obtain ⟨z, hz, hd⟩ := graphDist_witness T b a
    have hz' : T.proj (-z) = b - a := by rw [map_neg, hz, neg_sub]
    simpa [stepNorm, hd.symm] using graphDist_le_of_proj T hz'
  exact le_antisymm (h x y) (h y x)

theorem graphDist_triangle (x y z : G) :
    T.graphDist x z ≤ T.graphDist x y + T.graphDist y z := by
  obtain ⟨a, ha, hda⟩ := graphDist_witness T x y
  obtain ⟨b, hb, hdb⟩ := graphDist_witness T y z
  have hab : T.proj (a + b) = z - x := by rw [map_add, ha, hb]; abel
  refine (graphDist_le_of_proj T hab).trans ?_
  rw [← hda, ← hdb]
  unfold stepNorm
  have h₀ := Int.natAbs_add_le (a 0) (b 0)
  have h₁ := Int.natAbs_add_le (a 1) (b 1)
  simp only [Pi.add_apply]
  omega

private theorem walk_distance (c : ℕ → G)
    (hc : ∀ i, T.graphDist (c i) (c (i + 1)) ≤ 1) (j k : ℕ) :
    T.graphDist (c j) (c (j + k)) ≤ k := by
  induction k with
  | zero => simp [graphDist_self]
  | succ k ih =>
    exact (graphDist_triangle T (c j) (c (j + k)) (c (j + k + 1))).trans
      (add_le_add ih (hc (j + k)))

theorem graphDist_le_of_load {M h : ℕ} {P : Finset G} {x y : G}
    (hh : 1 ≤ h) (hP : T.load M P = h) (hx : x ∈ P) (hy : y ∈ P) :
    T.graphDist x y ≤ 3 * (M * h) := by
  have hne : {k | 1 ≤ k ∧ T.HasLoad M P k}.Nonempty := by
    by_contra! hn
    have hz : T.load M P = 0 := by rw [Periods.load, hn, Nat.sInf_empty]
    omega
  obtain ⟨_, c, hc, hmem⟩ := Nat.sInf_mem hne
  obtain ⟨j, hj, hxj⟩ := hmem x hx
  obtain ⟨k, hk, hyk⟩ := hmem y hy
  have hdist : T.graphDist (c j) (c k) ≤ M * h := by
    change j ≤ M * T.load M P at hj
    change k ≤ M * T.load M P at hk
    rw [hP] at hj hk
    rcases le_total j k with hjk | hkj
    · have h := walk_distance T c hc j (k - j)
      rw [Nat.add_sub_of_le hjk] at h
      exact h.trans ((Nat.sub_le _ _).trans hk)
    · rw [graphDist_comm]
      have h := walk_distance T c hc k (j - k)
      rw [Nat.add_sub_of_le hkj] at h
      exact h.trans ((Nat.sub_le _ _).trans hj)
  have h₁ := graphDist_triangle T x (c j) (c k)
  have h₂ := graphDist_triangle T x (c k) y
  rw [graphDist_comm T (c k) y] at h₂
  have hM : M ≤ M * h := by simpa using Nat.mul_le_mul_left M hh
  omega

open Classical in
theorem graphBall_card [Fintype G] (x : G) (r : ℕ) :
    (Finset.univ.filter fun y => T.graphDist x y ≤ r).card ≤ (2 * r + 1) ^ 2 := by
  let box : Fin (2 * r + 1) × Fin (2 * r + 1) → G := fun p =>
    x + T.proj ![(p.1.val : ℤ) - r, (p.2.val : ℤ) - r]
  have hin : (Finset.univ.filter fun y => T.graphDist x y ≤ r) ⊆ Finset.univ.image box := by
    intro y hy
    obtain ⟨z, hz, hdz⟩ := graphDist_witness T x y
    have hd : stepNorm z ≤ r := hdz.trans_le (Finset.mem_filter.mp hy).2
    have hcoord (k : Fin 2) : ∃ j : Fin (2 * r + 1), (j.val : ℤ) - r = z k := by
      have h₀ : (z 0).natAbs + (z 1).natAbs ≤ r := hd
      have hkr : (z k).natAbs ≤ r := by
        fin_cases k
        · change (z 0).natAbs ≤ r
          omega
        · change (z 1).natAbs ≤ r
          omega
      have hnonneg : 0 ≤ z k + (r : ℤ) := by omega
      have hcast := Int.toNat_of_nonneg hnonneg
      exact ⟨⟨(z k + (r : ℤ)).toNat, by omega⟩, by dsimp; omega⟩
    obtain ⟨i, hi⟩ := hcoord 0
    obtain ⟨j, hj⟩ := hcoord 1
    apply Finset.mem_image.mpr
    refine ⟨(i, j), Finset.mem_univ _, ?_⟩
    have hvec : ![(i.val : ℤ) - r, (j.val : ℤ) - r] = z := by
      funext k
      fin_cases k
      · exact hi
      · exact hj
    simp [box, hvec, hz]
  exact (Finset.card_le_card hin).trans
    (Finset.card_image_le.trans (by simp [Fintype.card_prod, pow_two]))

private theorem graphDist_adj {x y : G} (h : T.Adj x y) : T.graphDist x y ≤ 1 := by
  have step_le (v : G) (i : Fin 2) : T.graphDist v (v + T.step i) ≤ 1 := by
    have hproj : T.proj (unitStep i) = v + T.step i - v := by simp [Periods.step]
    exact (graphDist_le_of_proj T hproj).trans (by fin_cases i <;> decide)
  obtain ⟨i, h | h⟩ := h
  · rw [h]
    exact step_le _ _
  · rw [graphDist_comm, h]
    exact step_le _ _

private theorem walk_of_connection {x y : G}
    (h : Relation.ReflTransGen (fun a b : G => T.graphDist a b ≤ 1) x y) :
    ∃ (c : ℕ → G) (N : ℕ), (∀ i, T.graphDist (c i) (c (i + 1)) ≤ 1) ∧ c 0 = x ∧
      ∀ i, N ≤ i → c i = y := by
  induction h with
  | refl => exact ⟨fun _ => x, 0, by simp [graphDist_self], rfl, fun _ _ => rfl⟩
  | @tail b d _ hbd ih =>
    obtain ⟨c, N, hstep, hstart, hend⟩ := ih
    refine ⟨fun i => if i ≤ N then c i else d, N + 1, fun i => ?_, by simpa using hstart,
      fun i hi => by simp [show ¬ i ≤ N by omega]⟩
    rcases lt_trichotomy i N with h | rfl | h
    · simpa [h.le, Nat.succ_le_of_lt h] using hstep i
    · simpa [hend _ le_rfl] using hbd
    · simp [show ¬ i ≤ N by omega, show ¬ i + 1 ≤ N by omega, graphDist_self]

private theorem walk_covers {P : Finset G} (hP : T.Connected P) (x : G) (hx : x ∈ P)
    (Q : Finset G) (hQ : Q ⊆ P) :
    ∃ (c : ℕ → G) (N : ℕ), (∀ i, T.graphDist (c i) (c (i + 1)) ≤ 1) ∧ c N ∈ P ∧
      ∀ y ∈ Q, ∃ i ≤ N, c i = y := by
  classical
  induction Q using Finset.induction_on with
  | empty => exact ⟨fun _ => x, 0, by simp [graphDist_self], hx, by simp⟩
  | insert y Q hy ih =>
    have hyP := hQ (Finset.mem_insert_self _ _)
    obtain ⟨c, N, hstep, hend, hcover⟩ := ih (Finset.subset_insert _ _ |>.trans hQ)
    have hconn := Relation.ReflTransGen.mono
      (fun _ _ h => graphDist_adj T h.2) _ _ (hP _ hend y hyP)
    obtain ⟨d, M, hdstep, hdstart, hdend⟩ := walk_of_connection T hconn
    have he : ¬ N + M + 1 ≤ N := by omega
    refine ⟨fun i => if i ≤ N then c i else d (i - N), N + M + 1, ?_,
      by simpa [he, hdend _ (by omega : M ≤ N + M + 1 - N)] using hyP, ?_⟩
    · intro i
      rcases lt_trichotomy i N with h | rfl | h
      · simpa [h.le, Nat.succ_le_of_lt h] using hstep i
      · simpa [hdstart] using hdstep 0
      · simpa [show ¬ i ≤ N by omega, show ¬ i + 1 ≤ N by omega,
          show i + 1 - N = (i - N) + 1 by omega] using hdstep (i - N)
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨N + M + 1, le_rfl, by
          simp [he, hdend _ (by omega : M ≤ N + M + 1 - N)]⟩
      · obtain ⟨i, hi, hiz⟩ := hcover z hz
        exact ⟨i, by omega, by simpa [hi] using hiz⟩

theorem load_pos_of_connected {M : ℕ} {P : Finset G} (hM : 0 < M)
    (hP : T.Connected P) (hne : P.Nonempty) : 1 ≤ T.load M P := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨c, N, hc, _, hcover⟩ := walk_covers T hP x hx P (fun _ h => h)
  have h : {k | 1 ≤ k ∧ T.HasLoad M P k}.Nonempty := by
    refine ⟨N + 1, by omega, c, hc, fun y hy => ?_⟩
    obtain ⟨i, hi, rfl⟩ := hcover y hy
    have hNM : N + 1 ≤ M * (N + 1) := by
      simpa using Nat.mul_le_mul_right (N + 1) (show 1 ≤ M by omega)
    exact ⟨i, by omega, by simp [graphDist_self]⟩
  exact (Nat.sInf_mem h).1

end SigmaModel.LocSiteSums
