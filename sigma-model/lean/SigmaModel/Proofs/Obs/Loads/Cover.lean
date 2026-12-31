module

public import SigmaModel.Proofs.Obs.Loads.Walk
import SigmaModel.Proofs.Obs.Loads.LoadSize

/-!
# Walks covering enlarged balls (L1053–L1057)

Each radius-`KM` ball is covered by a bounded number of radius-`M` balls.
Round each coordinate to a multiple of `M` in the plane, and visit the projected
centres by a finite tour. This also works when periods identify some centres.
-/

public section

namespace SigmaModel.ObsLoads

variable {G : Type} [AddCommGroup G] {T : Periods G}

private theorem round_coordinate {M K : ℕ} (hM : 0 < M) {x : ℤ}
    (hx : x.natAbs ≤ K * M) :
    ∃ v : ℤ, -(K : ℤ) ≤ v ∧ v ≤ (K : ℤ) ∧ 2 * |x - (M : ℤ) * v| ≤ M := by
  let m : ℤ := M
  let k : ℤ := K
  let u := x + m / 2
  let v := u / m
  have hm : 0 < m := by
    change (0 : ℤ) < (M : ℤ)
    exact_mod_cast hM
  have hr := Int.emod_nonneg u hm.ne'
  have hr' := Int.emod_lt_of_pos u hm
  have he : m * v + u % m = x + m / 2 := Int.mul_ediv_add_emod u m
  have hx' : - (m * k) ≤ x ∧ x ≤ m * k := by
    have h : (x.natAbs : ℤ) ≤ m * k := by
      have h' : (x.natAbs : ℤ) ≤ (K : ℤ) * M := by exact_mod_cast hx
      simpa [m, k, mul_comm] using h'
    omega
  have vlo : -k ≤ v := by
    by_contra! h
    have h' := mul_le_mul_of_nonneg_left (show v + 1 ≤ -k by omega) hm.le
    rw [mul_add, mul_one, mul_neg] at h'
    omega
  have vhi : v ≤ k := by
    by_contra! h
    have h' := mul_le_mul_of_nonneg_left (show k + 1 ≤ v by omega) hm.le
    rw [mul_add, mul_one] at h'
    omega
  refine ⟨v, vlo, vhi, ?_⟩
  change 2 * |x - m * v| ≤ m
  rw [show (2 : ℤ) * |x - m * v| = |2 * (x - m * v)| by rw [abs_mul, abs_two], abs_le]
  constructor <;> omega

/-- A bound for the length of the tour of mesh points, in units of the load scale. -/
def meshCost (K : ℕ) : ℕ := 2 * (2 * K) * (2 * K + 1) ^ 2

private theorem mesh_route (T : Periods G) (a : G) (K M : ℕ) (hM : 0 < M) :
    ∃ p : Route T a a (M * meshCost K),
      ∀ x, T.graphDist a x ≤ K * M →
        ∃ i ≤ M * meshCost K, T.graphDist x (p.atStep i) ≤ M := by
  classical
  let box := Finset.Icc (fun _ : Fin 2 => -(K : ℤ)) (fun _ => (K : ℤ))
  let scaled (v : Lattice) : Lattice := fun i => (M : ℤ) * v i
  let S := box.image (fun v => a + T.proj (scaled v))
  have hS : S.card ≤ (2 * K + 1) ^ 2 :=
    Finset.card_image_le.trans (card_lattice_box K).le
  have hdist (y : G) (hy : y ∈ S) : T.graphDist a y ≤ 2 * K * M := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hv
    have hv' (i : Fin 2) : (v i).natAbs ≤ K := by
      have hlow : -(K : ℤ) ≤ v i := h₁ i
      have hupp : v i ≤ (K : ℤ) := h₂ i
      rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
      exact abs_le.mpr ⟨hlow, hupp⟩
    refine (graphDist_le T (z := scaled v) (by simp)).trans ?_
    simp only [stepNorm, scaled, Int.natAbs_mul, Int.natAbs_natCast, ← Nat.mul_add]
    rw [Nat.mul_comm (2 * K) M]
    exact Nat.mul_le_mul_left M (by have := hv' 0; have := hv' 1; omega)
  obtain ⟨p, hp⟩ := route_visit_finset S a (2 * K * M) hdist
  have hlen : 2 * (2 * K * M) * S.card ≤ M * meshCost K := by
    unfold meshCost
    calc
      _ ≤ 2 * (2 * K * M) * (2 * K + 1) ^ 2 := Nat.mul_le_mul_left _ hS
      _ = _ := by ring
  let q : Route T a a (M * meshCost K) :=
    ⟨p.atStep, p.first, fun i hi => p.finish i (hlen.trans hi), p.step⟩
  refine ⟨q, fun x hx => ?_⟩
  obtain ⟨z, hz, hn⟩ := graphDist_witness T a x
  have hz' (i : Fin 2) : (z i).natAbs ≤ K * M := by
    rw [← hn, stepNorm] at hx
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> omega
  choose v hv₁ hv₂ hv₃ using fun i => round_coordinate hM (hz' i)
  have hvs : a + T.proj (scaled v) ∈ S :=
    Finset.mem_image.mpr ⟨v, Finset.mem_Icc.mpr ⟨hv₁, hv₂⟩, rfl⟩
  obtain ⟨i, hi, he⟩ := hp _ hvs
  refine ⟨i, hi.trans hlen, ?_⟩
  change T.graphDist x (p.atStep i) ≤ M
  rw [he, graphDist_symm T x]
  refine (graphDist_le T (z := z - scaled v) ?_).trans ?_
  · rw [map_sub, hz]
    abel
  · simp only [stepNorm, Pi.sub_apply, scaled]
    have h₀ := hv₃ 0
    have h₁ := hv₃ 1
    rw [← Nat.cast_le (α := ℤ), Nat.cast_add, Int.natCast_natAbs, Int.natCast_natAbs]
    omega

private theorem cover_route (T : Periods G) (K M : ℕ) (hM : 0 < M) (c : ℕ → G)
    (hc : ∀ i, T.graphDist (c i) (c (i + 1)) ≤ K * M) (N : ℕ) :
    ∃ p : Route T (c 0) (c N) (M * ((meshCost K + K + 1) * (N + 1))),
      ∀ x j, j ≤ N → T.graphDist (c j) x ≤ K * M →
        ∃ i ≤ M * ((meshCost K + K + 1) * (N + 1)), T.graphDist x (p.atStep i) ≤ M := by
  let B := meshCost K + K + 1
  induction N with
  | zero =>
    obtain ⟨p, hp⟩ := mesh_route T (c 0) K M hM
    have hl : M * meshCost K ≤ M * (B * (0 + 1)) := by
      apply Nat.mul_le_mul_left
      simp only [Nat.zero_add, Nat.mul_one]
      dsimp [B]
      omega
    exact ⟨⟨p.atStep, p.first, fun i hi => p.finish i (hl.trans hi), p.step⟩,
      fun x j hj hx => by
        obtain rfl : j = 0 := by omega
        obtain ⟨i, hi, hd⟩ := hp x hx
        exact ⟨i, hi.trans hl, hd⟩⟩
  | succ N ih =>
    obtain ⟨p, hp⟩ := ih
    have hlink : T.graphDist (c N) (c (N + 1)) ≤ M * (K + 1) :=
      (hc N).trans (by rw [Nat.mul_comm K M]; gcongr; omega)
    obtain ⟨q⟩ := route_between hlink
    obtain ⟨r, hr⟩ := mesh_route T (c (N + 1)) K M hM
    change ∃ p : Route T (c 0) (c (N + 1)) (M * (B * (N + 1 + 1))), _
    rw [show M * (B * (N + 1 + 1)) = M * (B * (N + 1)) + M * (K + 1) + M * meshCost K
      by dsimp [B]; ring]
    refine ⟨(p.append q).append r, fun x j hj hx => ?_⟩
    by_cases hj' : j ≤ N
    · obtain ⟨i, hi, hd⟩ := hp x j hj' hx
      have hi' : i ≤ M * (B * (N + 1)) := hi
      refine ⟨i, by omega, ?_⟩
      simpa only [(p.append q).append_left r (by omega : i ≤ _), p.append_left q hi] using hd
    · obtain rfl : j = N + 1 := by omega
      obtain ⟨i, hi, hd⟩ := hr x hx
      exact ⟨_, Nat.add_le_add_left hi _, by rwa [(p.append q).append_right r i]⟩

theorem load_le_of_centres (T : Periods G) (K M : ℕ) (hM : 0 < M) (P : Finset G)
    (c : ℕ → G) (N : ℕ) (hc : ∀ i, T.graphDist (c i) (c (i + 1)) ≤ K * M)
    (hP : ∀ x ∈ P, ∃ j ≤ N, T.graphDist (c j) x ≤ K * M) :
    T.load M P ≤ (meshCost K + K + 1) * (N + 1) := by
  obtain ⟨p, hp⟩ := cover_route T K M hM c hc N
  refine load_min (Nat.mul_pos (by omega) (by omega)) ⟨p.atStep, p.step, fun x hx => ?_⟩
  obtain ⟨j, hj, hd⟩ := hP x hx
  exact hp x j hj hd

end SigmaModel.ObsLoads
