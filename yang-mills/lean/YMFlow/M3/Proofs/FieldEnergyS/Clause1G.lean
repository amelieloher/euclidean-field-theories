module

public import YMFlow.M3.Proofs.FieldEnergyS.InsPi
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# l.fieldenergy, stage A6: the contraction of a connected graph (clause 1 of `F2AbsConvS`, generic)

The factors of the contraction of a graph `Γ` at the labels `ℓ` of its slots: a vertex coefficient `Vf κ d is k`
and a line coefficient `Lf k i j`. If they have polynomial growth and decay exponentially in the lengths
`vlen is = Σ_{r,r'} |x_r - x_{r'}|` and `|x_i - x_j|` (`VB`, `LB`), the product is at most
`C (1 + Σ_s|x_s|)^Q e^{-a L(ℓ)}` with `L` the sum of the lengths (`prod_bound`). For a connected graph every slot is joined
to the slot `0` by a chain of vertices and lines, so `|x_s - x_0| ≤ (3 · length + 1) L` (`walk_le`); with `x_0` in the
cell, the product is at most `C' Π_s e^{-α|x_s|}`, summable over the labels (`clause1_gen`).
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ}

/-- The length of a vertex: the sum of the distances of its labels. -/
def vlen {d : ℕ} (is : Fin d → FLab N) : ℝ := ∑ r, ∑ r', (pdist (is r).1.1 (is r').1.1 : ℝ)

/-- The polynomial weight of a vertex. -/
def vpol {d : ℕ} (is : Fin d → FLab N) : ℝ := ∑ r, (pdist (is r).1.1 0 : ℝ)

theorem vlen_nonneg {d : ℕ} (is : Fin d → FLab N) : 0 ≤ vlen is :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem vpol_nonneg {d : ℕ} (is : Fin d → FLab N) : 0 ≤ vpol is :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- **The bounds of the vertex coefficients.** -/
def VB (Vf : VKind → (d : ℕ) → (Fin d → FLab N) → ℕ → ℝ) : Prop :=
  ∀ (κ : VKind) (d k : ℕ), ∃ C : ℝ, ∃ p : ℕ, ∃ a : ℝ, 0 ≤ C ∧ 0 < a ∧ ((κ = .phi → 3 ≤ d) →
    ∀ is : Fin d → FLab N, |Vf κ d is k| ≤ C * (1 + vpol is) ^ p * Real.exp (-(a * vlen is)))

/-- **The bounds of the line coefficients.** -/
def LB (Lf : ℕ → FLab N → FLab N → ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∃ p : ℕ, ∃ a : ℝ, 0 ≤ C ∧ 0 < a ∧ ∀ i j : FLab N,
    |Lf k i j| ≤ C * (1 + (pdist i.1.1 0 : ℝ) + pdist j.1.1 0) ^ p * Real.exp (-(a * pdist i.1.1 j.1.1))

variable {n m : ℕ}

/-- The factors of the contraction (as `graphFactor`). -/
def gF (Vf : VKind → (d : ℕ) → (Fin d → FLab N) → ℕ → ℝ) (Lf : ℕ → FLab N → FLab N → ℝ) (Γ : VacGraph n m)
    (ℓ : Fin m → FLab N) : Fin n ⊕ Fin m → ℕ → ℝ
  | .inl v => fun k => Vf (Γ.kind v) (Γ.deg v) (fun r => ℓ (Γ.slots v r)) k
  | .inr s => fun k => if s < Γ.pair s then Lf k (ℓ s) (ℓ (Γ.pair s)) else if k = 0 then 1 else 0

/-- The length of the line at a slot (counted at its smaller slot). -/
def lineLen (Γ : VacGraph n m) (ℓ : Fin m → FLab N) (s : Fin m) : ℝ :=
  if s < Γ.pair s then (pdist (ℓ s).1.1 (ℓ (Γ.pair s)).1.1 : ℝ) else 0

theorem lineLen_nonneg (Γ : VacGraph n m) (ℓ : Fin m → FLab N) (s : Fin m) : 0 ≤ lineLen Γ ℓ s := by
  unfold lineLen; split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

/-- The length of the graph at the labels. -/
def gL (Γ : VacGraph n m) (ℓ : Fin m → FLab N) : ℝ :=
  ∑ v, vlen (fun r => ℓ (Γ.slots v r)) + ∑ s, lineLen Γ ℓ s

/-- The polynomial weight of the labels. -/
def gP (ℓ : Fin m → FLab N) : ℝ := ∑ s, (pdist (ℓ s).1.1 0 : ℝ)

theorem gL_nonneg (Γ : VacGraph n m) (ℓ : Fin m → FLab N) : 0 ≤ gL Γ ℓ :=
  add_nonneg (Finset.sum_nonneg fun _ _ => vlen_nonneg _) (Finset.sum_nonneg fun _ _ => lineLen_nonneg _ _ _)

theorem gP_nonneg (ℓ : Fin m → FLab N) : 0 ≤ gP ℓ := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem pdist_tri (x y z : Pt ℤ) : (pdist x z : ℝ) ≤ pdist x y + pdist y z := by
  exact_mod_cast YMFlow.Lib.LatticeSym.pdist_triangle x y z

theorem exists_slot (Γ : VacGraph n m) {s : Fin m} {v : Fin n} (hs : Γ.vert s = v) : ∃ r, Γ.slots v r = s := by
  have h : s ∈ ((Finset.univ.filter fun s' => Γ.vert s' = v : Finset (Fin m)) : Set (Fin m)) := by simp [hs]
  rw [← Finset.range_orderEmbOfFin _ rfl] at h
  obtain ⟨r, hr⟩ := h
  exact ⟨r, hr⟩

theorem slots_injective (Γ : VacGraph n m) (v : Fin n) : Function.Injective (Γ.slots v) :=
  ((Finset.univ.filter fun s' => Γ.vert s' = v).orderEmbOfFin rfl).injective

theorem vlen_le_gL (Γ : VacGraph n m) (ℓ : Fin m → FLab N) (v : Fin n) :
    vlen (fun r => ℓ (Γ.slots v r)) ≤ gL Γ ℓ := by
  unfold gL
  have h1 := Finset.single_le_sum (f := fun v => vlen (fun r => ℓ (Γ.slots v r))) (fun v _ => vlen_nonneg _)
    (Finset.mem_univ v)
  have h2 : 0 ≤ ∑ s, lineLen Γ ℓ s := Finset.sum_nonneg fun _ _ => lineLen_nonneg _ _ _
  linarith

theorem slot_le (Γ : VacGraph n m) (ℓ : Fin m → FLab N) {s1 s2 : Fin m} {v : Fin n} (h1 : Γ.vert s1 = v)
    (h2 : Γ.vert s2 = v) : (pdist (ℓ s1).1.1 (ℓ s2).1.1 : ℝ) ≤ gL Γ ℓ := by
  obtain ⟨r1, rfl⟩ := exists_slot Γ h1
  obtain ⟨r2, rfl⟩ := exists_slot Γ h2
  refine le_trans ?_ (vlen_le_gL Γ ℓ v)
  unfold vlen
  refine le_trans ?_ (Finset.single_le_sum (f := fun r => ∑ r', (pdist (ℓ (Γ.slots v r)).1.1
    (ℓ (Γ.slots v r')).1.1 : ℝ)) (fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ r1))
  exact Finset.single_le_sum (f := fun r' => (pdist (ℓ (Γ.slots v r1)).1.1 (ℓ (Γ.slots v r')).1.1 : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ r2)

theorem lineLen_le_gL (Γ : VacGraph n m) (ℓ : Fin m → FLab N) (s : Fin m) : lineLen Γ ℓ s ≤ gL Γ ℓ := by
  unfold gL
  have h1 := Finset.single_le_sum (f := fun s => lineLen Γ ℓ s) (fun s _ => lineLen_nonneg _ _ _)
    (Finset.mem_univ s)
  have h2 : 0 ≤ ∑ v, vlen (fun r => ℓ (Γ.slots v r)) := Finset.sum_nonneg fun _ _ => vlen_nonneg _
  linarith

theorem pair_le (Γ : VacGraph n m) (hv : Γ.IsValid) (ℓ : Fin m → FLab N) (s : Fin m) :
    (pdist (ℓ s).1.1 (ℓ (Γ.pair s)).1.1 : ℝ) ≤ gL Γ ℓ := by
  rcases lt_or_gt_of_ne (hv.2.1 s).symm with h | h
  · refine le_trans (le_of_eq ?_) (lineLen_le_gL Γ ℓ s)
    unfold lineLen; rw [if_pos h]
  · refine le_trans (le_of_eq ?_) (lineLen_le_gL Γ ℓ (Γ.pair s))
    unfold lineLen
    rw [hv.1 s, if_pos h, YMFlow.Lib.LatticeSym.pdist_comm' (ℓ s).1.1]

/-- **The chain of a walk.** -/
theorem walk_le (Γ : VacGraph n m) (hv : Γ.IsValid) (ℓ : Fin m → FLab N) {v w : Fin n}
    (p : (SimpleGraph.fromRel fun v w => ∃ s, Γ.vert s = v ∧ Γ.vert (Γ.pair s) = w).Walk v w) :
    ∀ s1 s2 : Fin m, Γ.vert s1 = v → Γ.vert s2 = w →
      (pdist (ℓ s1).1.1 (ℓ s2).1.1 : ℝ) ≤ (3 * p.length + 1) * gL Γ ℓ := by
  have hL := gL_nonneg Γ ℓ
  induction p with
  | nil =>
    intro s1 s2 h1 h2
    simp only [SimpleGraph.Walk.length_nil, Nat.cast_zero, mul_zero, zero_add, one_mul]
    exact slot_le Γ ℓ h1 h2
  | cons hadj p ih =>
    intro s1 s2 h1 h2
    rw [SimpleGraph.fromRel_adj] at hadj
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have hp0 : (0 : ℝ) ≤ p.length := Nat.cast_nonneg _
    obtain ⟨-, ⟨s, hs1, hs2⟩ | ⟨s, hs1, hs2⟩⟩ := hadj
    · have a1 := slot_le Γ ℓ h1 hs1
      have a2 := pair_le Γ hv ℓ s
      have a3 := ih _ _ hs2 h2
      have t1 := pdist_tri (ℓ s1).1.1 (ℓ s).1.1 (ℓ s2).1.1
      have t2 := pdist_tri (ℓ s).1.1 (ℓ (Γ.pair s)).1.1 (ℓ s2).1.1
      nlinarith
    · have a1 := slot_le Γ ℓ h1 hs2
      have a2 := pair_le Γ hv ℓ s
      have a3 := ih _ _ hs1 h2
      have t1 := pdist_tri (ℓ s1).1.1 (ℓ (Γ.pair s)).1.1 (ℓ s2).1.1
      have t2 := pdist_tri (ℓ (Γ.pair s)).1.1 (ℓ s).1.1 (ℓ s2).1.1
      rw [YMFlow.Lib.LatticeSym.pdist_comm' (ℓ (Γ.pair s)).1.1 (ℓ s).1.1] at t2
      nlinarith

/-- **Connected graphs**: the distances to the slot `0` are bounded by the length. -/
theorem dist_le (Γ : VacGraph n m) (hv : Γ.IsValid) (hc : Γ.IsConnected) (h : 0 < m) :
    ∃ Kg : ℝ, 1 ≤ Kg ∧ ∀ ℓ : Fin m → FLab N,
      ∑ s, (pdist (ℓ s).1.1 (ℓ ⟨0, h⟩).1.1 : ℝ) ≤ Kg * gL Γ ℓ := by
  have hw : ∀ s : Fin m, ∃ k : ℕ, ∀ ℓ : Fin m → FLab N,
      (pdist (ℓ s).1.1 (ℓ ⟨0, h⟩).1.1 : ℝ) ≤ (3 * k + 1) * gL Γ ℓ := by
    intro s
    obtain ⟨p⟩ := hc.preconnected (Γ.vert s) (Γ.vert ⟨0, h⟩)
    exact ⟨p.length, fun ℓ => walk_le Γ hv ℓ p s ⟨0, h⟩ rfl rfl⟩
  choose k hk using hw
  refine ⟨1 + ∑ s, (3 * (k s : ℝ) + 1), ?_, fun ℓ => ?_⟩
  · have : 0 ≤ ∑ s, (3 * (k s : ℝ) + 1) := Finset.sum_nonneg fun _ _ => by positivity
    linarith
  · have hL := gL_nonneg Γ ℓ
    calc ∑ s, (pdist (ℓ s).1.1 (ℓ ⟨0, h⟩).1.1 : ℝ) ≤ ∑ s, (3 * (k s : ℝ) + 1) * gL Γ ℓ :=
          Finset.sum_le_sum fun s _ => hk s ℓ
      _ = (∑ s, (3 * (k s : ℝ) + 1)) * gL Γ ℓ := by rw [Finset.sum_mul]
      _ ≤ _ := by nlinarith

theorem vpol_le_gP (Γ : VacGraph n m) (ℓ : Fin m → FLab N) (v : Fin n) :
    vpol (fun r => ℓ (Γ.slots v r)) ≤ gP ℓ := by
  unfold vpol gP
  rw [← Finset.sum_image (f := fun s => (pdist (ℓ s).1.1 0 : ℝ)) (s := Finset.univ)
    (fun x _ y _ hxy => slots_injective Γ v hxy)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.cast_nonneg _

theorem two_le_gP (ℓ : Fin m → FLab N) {s s' : Fin m} (h : s ≠ s') :
    (pdist (ℓ s).1.1 0 : ℝ) + pdist (ℓ s').1.1 0 ≤ gP ℓ := by
  unfold gP
  rw [← Finset.sum_pair (f := fun s => (pdist (ℓ s).1.1 0 : ℝ)) h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.cast_nonneg _

/-- A common rate below finitely many positive rates. -/
theorem rate_le {a S : ℝ} (ha : 0 < a) (hS : 1 / a ≤ S) : 1 / (1 + S) ≤ a := by
  have h0 : 0 < 1 / a := by positivity
  rw [div_le_iff₀ (by linarith)]
  have : a * (1 / a) = 1 := by field_simp
  nlinarith

/-- **The product of the factors.** -/
theorem prod_bound {Vf : VKind → (d : ℕ) → (Fin d → FLab N) → ℕ → ℝ} {Lf : ℕ → FLab N → FLab N → ℝ}
    (hVB : VB Vf) (hLB : LB Lf) (Γ : VacGraph n m) (hv : Γ.IsValid) (j : ℕ) :
    ∃ C : ℝ, ∃ Q : ℕ, ∃ a : ℝ, 0 ≤ C ∧ 0 < a ∧ ∀ (c : Fin n ⊕ Fin m → Fin (j + 1)) (ℓ : Fin m → FLab N),
      ∏ k, |gF Vf Lf Γ ℓ k (c k)| ≤ C * (1 + gP ℓ) ^ Q * Real.exp (-(a * gL Γ ℓ)) := by
  choose CV pV aV hCV haV hV using hVB
  choose CL pL aL hCL haL hL using hLB
  set Cu : ℝ := 1 + ∑ v : Fin n, ∑ k : Fin (j + 1), CV (Γ.kind v) (Γ.deg v) k + ∑ k : Fin (j + 1), CL k
  set pu : ℕ := ∑ v : Fin n, ∑ k : Fin (j + 1), pV (Γ.kind v) (Γ.deg v) k + ∑ k : Fin (j + 1), pL k
  set S : ℝ := ∑ v : Fin n, ∑ k : Fin (j + 1), 1 / aV (Γ.kind v) (Γ.deg v) k + ∑ k : Fin (j + 1), 1 / aL k
  set au : ℝ := 1 / (1 + S)
  have hSV0 : 0 ≤ ∑ v : Fin n, ∑ k : Fin (j + 1), 1 / aV (Γ.kind v) (Γ.deg v) k :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun k _ => (one_div_pos.2 (haV _ _ _)).le
  have hSL0 : 0 ≤ ∑ k : Fin (j + 1), 1 / aL k := Finset.sum_nonneg fun k _ => (one_div_pos.2 (haL _)).le
  have hS0 : 0 ≤ S := add_nonneg hSV0 hSL0
  have hau : 0 < au := by positivity
  have hCV0 : 0 ≤ ∑ v : Fin n, ∑ k : Fin (j + 1), CV (Γ.kind v) (Γ.deg v) k :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun k _ => hCV _ _ _
  have hCL0 : 0 ≤ ∑ k : Fin (j + 1), CL k := Finset.sum_nonneg fun k _ => hCL _
  have hCu1 : 1 ≤ Cu := by linarith
  have hCu0 : 0 ≤ Cu := by linarith
  -- the vertex constants
  have hCVle : ∀ v (k : Fin (j + 1)), CV (Γ.kind v) (Γ.deg v) k ≤ Cu := by
    intro v k
    have h1 := Finset.single_le_sum (f := fun k : Fin (j + 1) => CV (Γ.kind v) (Γ.deg v) k)
      (fun k _ => hCV _ _ _) (Finset.mem_univ k)
    have h2 := Finset.single_le_sum (f := fun v : Fin n => ∑ k : Fin (j + 1), CV (Γ.kind v) (Γ.deg v) k)
      (fun v _ => Finset.sum_nonneg fun k _ => hCV _ _ _) (Finset.mem_univ v)
    linarith
  have hCLle : ∀ k : Fin (j + 1), CL k ≤ Cu := by
    intro k
    have h1 := Finset.single_le_sum (f := fun k : Fin (j + 1) => CL k) (fun k _ => hCL _) (Finset.mem_univ k)
    linarith
  have hpVle : ∀ v (k : Fin (j + 1)), pV (Γ.kind v) (Γ.deg v) k ≤ pu := by
    intro v k
    have h1 := Finset.single_le_sum (f := fun k : Fin (j + 1) => pV (Γ.kind v) (Γ.deg v) k)
      (fun k _ => Nat.zero_le _) (Finset.mem_univ k)
    have h2 := Finset.single_le_sum (f := fun v : Fin n => ∑ k : Fin (j + 1), pV (Γ.kind v) (Γ.deg v) k)
      (fun v _ => Nat.zero_le _) (Finset.mem_univ v)
    omega
  have hpLle : ∀ k : Fin (j + 1), pL k ≤ pu := by
    intro k
    have h1 := Finset.single_le_sum (f := fun k : Fin (j + 1) => pL k) (fun k _ => Nat.zero_le _)
      (Finset.mem_univ k)
    omega
  have haVle : ∀ v (k : Fin (j + 1)), au ≤ aV (Γ.kind v) (Γ.deg v) k := by
    intro v k
    refine rate_le (haV _ _ _) ?_
    have h1 := Finset.single_le_sum (f := fun k : Fin (j + 1) => 1 / aV (Γ.kind v) (Γ.deg v) k)
      (fun k _ => (one_div_pos.2 (haV _ _ _)).le) (Finset.mem_univ k)
    have h2 := Finset.single_le_sum (f := fun v : Fin n => ∑ k : Fin (j + 1), 1 / aV (Γ.kind v) (Γ.deg v) k)
      (fun v _ => Finset.sum_nonneg fun k _ => (one_div_pos.2 (haV _ _ _)).le) (Finset.mem_univ v)
    linarith
  have haLle : ∀ k : Fin (j + 1), au ≤ aL k := by
    intro k
    refine rate_le (haL _) ?_
    have h1 := Finset.single_le_sum (f := fun k : Fin (j + 1) => 1 / aL k) (fun k _ => (one_div_pos.2 (haL _)).le)
      (Finset.mem_univ k)
    linarith
  refine ⟨Cu ^ (n + m), pu * (n + m), au, by positivity, hau, fun c ℓ => ?_⟩
  set P : ℝ := 1 + gP ℓ
  have hP1 : 1 ≤ P := by have := gP_nonneg ℓ; simp only [P]; linarith
  have hP0 : 0 ≤ P := by linarith
  -- each vertex
  have hv1 : ∀ v : Fin n, |gF Vf Lf Γ ℓ (.inl v) (c (.inl v))| ≤
      Cu * P ^ pu * Real.exp (-(au * vlen (fun r => ℓ (Γ.slots v r)))) := by
    intro v
    have h := hV (Γ.kind v) (Γ.deg v) (c (.inl v)) (hv.2.2 v) (fun r => ℓ (Γ.slots v r))
    refine h.trans ?_
    have hvp := vpol_le_gP Γ ℓ v
    have hl0 := vlen_nonneg (fun r => ℓ (Γ.slots v r))
    have e1 : (1 + vpol (fun r => ℓ (Γ.slots v r))) ^ pV (Γ.kind v) (Γ.deg v) (c (.inl v)) ≤ P ^ pu :=
      (pow_le_pow_left₀ (by have := vpol_nonneg (fun r => ℓ (Γ.slots v r)); linarith) (by simp only [P]; linarith)
        _).trans (pow_le_pow_right₀ hP1 (hpVle v _))
    have e2 : Real.exp (-(aV (Γ.kind v) (Γ.deg v) (c (.inl v)) * vlen (fun r => ℓ (Γ.slots v r)))) ≤
        Real.exp (-(au * vlen (fun r => ℓ (Γ.slots v r)))) :=
      Real.exp_le_exp.2 (by nlinarith [haVle v (c (.inl v))])
    exact mul_le_mul (mul_le_mul (hCVle v _) e1
      (pow_nonneg (by linarith [vpol_nonneg (fun r => ℓ (Γ.slots v r))]) _) hCu0) e2 (Real.exp_pos _).le
      (mul_nonneg hCu0 (pow_nonneg hP0 _))
  -- each slot
  have hs1 : ∀ s : Fin m, |gF Vf Lf Γ ℓ (.inr s) (c (.inr s))| ≤
      Cu * P ^ pu * Real.exp (-(au * lineLen Γ ℓ s)) := by
    intro s
    simp only [gF, lineLen]
    split_ifs with hs h0
    · have h := hL (c (.inr s)) (ℓ s) (ℓ (Γ.pair s))
      refine h.trans ?_
      have hne : s ≠ Γ.pair s := (hv.2.1 s).symm
      have h2 := two_le_gP ℓ hne
      have e1 : (1 + (pdist (ℓ s).1.1 0 : ℝ) + pdist (ℓ (Γ.pair s)).1.1 0) ^ pL (c (.inr s)) ≤ P ^ pu :=
        (pow_le_pow_left₀ (by positivity) (by simp only [P]; linarith) _).trans
          (pow_le_pow_right₀ hP1 (hpLle _))
      have e2 : Real.exp (-(aL (c (.inr s)) * pdist (ℓ s).1.1 (ℓ (Γ.pair s)).1.1)) ≤
          Real.exp (-(au * pdist (ℓ s).1.1 (ℓ (Γ.pair s)).1.1)) := by
        have : (0 : ℝ) ≤ pdist (ℓ s).1.1 (ℓ (Γ.pair s)).1.1 := Nat.cast_nonneg _
        exact Real.exp_le_exp.2 (by nlinarith [haLle (c (.inr s))])
      exact mul_le_mul (mul_le_mul (hCLle _) e1 (by positivity) hCu0) e2 (Real.exp_pos _).le
        (mul_nonneg hCu0 (by positivity))
    · rw [abs_one, mul_zero, neg_zero, Real.exp_zero, mul_one]
      exact one_le_mul_of_one_le_of_one_le hCu1 (one_le_pow₀ hP1)
    · rw [abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
      positivity
  rw [Fintype.prod_sum_type]
  calc (∏ v, |gF Vf Lf Γ ℓ (.inl v) (c (.inl v))|) * ∏ s, |gF Vf Lf Γ ℓ (.inr s) (c (.inr s))|
      ≤ (∏ v : Fin n, Cu * P ^ pu * Real.exp (-(au * vlen (fun r => ℓ (Γ.slots v r))))) *
          ∏ s : Fin m, Cu * P ^ pu * Real.exp (-(au * lineLen Γ ℓ s)) :=
        mul_le_mul (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun v _ => hv1 v)
          (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun s _ => hs1 s)
          (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)
    _ = Cu ^ (n + m) * P ^ (pu * (n + m)) * Real.exp (-(au * gL Γ ℓ)) := by
        have hx : Real.exp (-(au * gL Γ ℓ)) =
            Real.exp (∑ v : Fin n, -(au * vlen (fun r => ℓ (Γ.slots v r)))) *
              Real.exp (∑ s : Fin m, -(au * lineLen Γ ℓ s)) := by
          rw [← Real.exp_add, gL, Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          congr 1
          ring
        rw [hx, Real.exp_sum, Real.exp_sum, pow_mul, pow_add, pow_add]
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring

/-- **Clause 1 of `F2AbsConvS`**, generic in the factors. -/
theorem clause1_gen {Vf : VKind → (d : ℕ) → (Fin d → FLab N) → ℕ → ℝ} {Lf : ℕ → FLab N → FLab N → ℝ}
    (hVB : VB Vf) (hLB : LB Lf) (Γ : VacGraph n m) (h : 0 < m) (hv : Γ.IsValid) (hc : Γ.IsConnected) (b j : ℕ) :
    Summable fun ℓ : Fin m → FLab N =>
      |if InCellB b (ℓ ⟨0, h⟩).1.1 then coefProdN (gF Vf Lf Γ ℓ) j else 0| := by
  obtain ⟨C, Q, a, hC, ha, hP⟩ := prod_bound hVB hLB Γ hv j
  obtain ⟨Kg, hKg, hK⟩ := dist_le Γ hv hc h
  have hKg0 : 0 < Kg := by linarith
  set α : ℝ := a / (2 * Kg)
  have hα : 0 < α := by positivity
  set g : FLab N → ℝ := fun i => Real.exp (-(α * pdist i.1.1 0))
  have hg0 : ∀ i, 0 ≤ g i := fun i => (Real.exp_pos _).le
  have hgs : Summable g := by
    have h1 := (YMFlow.Lib.Critical.hasSum_lab (N := N) (fun x => by positivity) (YMFlow.Lib.Series.summable_row hα 0 0)).summable
    refine h1.congr fun z => ?_
    simp only [pow_zero, one_mul, g]
    rw [YMFlow.Lib.LatticeSym.pdist_comm' 0]
  have hG := YMFlow.Lib.Series.summable_pi_prod_TaylorRules _ hgs hg0 m
  set B : ℝ := (m : ℝ) * b
  set Cf : ℝ := C * (1 + B) ^ Q * YMFlow.Lib.Series.powA Q (a / Kg) * Real.exp (α * b) ^ m
  have hCf : 0 ≤ Cf := by
    have := YMFlow.Lib.Series.powA_nonneg Q (show 0 < a / Kg by positivity)
    positivity
  set nc : ℝ := (((j + 1) ^ (n + m) : ℕ) : ℝ)
  refine ((hG.mul_left (nc * Cf)).of_nonneg_of_le (fun _ => abs_nonneg _) fun ℓ => ?_)
  split_ifs with hcell
  · -- the key bound
    have hx0 : (pdist (ℓ ⟨0, h⟩).1.1 0 : ℝ) ≤ b := by
      have : pdist (ℓ ⟨0, h⟩).1.1 0 ≤ b := by
        rw [YMFlow.Lib.LatticeSym.pdist_le_iff]
        intro k
        have := hcell k
        simp only [Pi.zero_apply, sub_zero]
        omega
      exact_mod_cast this
    have hL := gL_nonneg Γ ℓ
    have hd := hK ℓ
    have hsx : ∀ s, (pdist (ℓ s).1.1 0 : ℝ) ≤ pdist (ℓ s).1.1 (ℓ ⟨0, h⟩).1.1 + b := fun s =>
      (pdist_tri _ (ℓ ⟨0, h⟩).1.1 0).trans (by linarith)
    have hgP : gP ℓ ≤ Kg * gL Γ ℓ + B := by
      unfold gP
      calc ∑ s, (pdist (ℓ s).1.1 0 : ℝ) ≤ ∑ s, ((pdist (ℓ s).1.1 (ℓ ⟨0, h⟩).1.1 : ℝ) + b) :=
            Finset.sum_le_sum fun s _ => hsx s
        _ = ∑ s, (pdist (ℓ s).1.1 (ℓ ⟨0, h⟩).1.1 : ℝ) + B := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := by linarith
    have hB0 : 0 ≤ B := by positivity
    set y : ℝ := Kg * gL Γ ℓ
    have hy0 : 0 ≤ y := by positivity
    have hpol : (1 + gP ℓ) ^ Q ≤ (1 + B) ^ Q * (1 + y) ^ Q := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by have := gP_nonneg ℓ; linarith) (by nlinarith) Q
    have hexp1 : (1 + y) ^ Q * Real.exp (-(a * gL Γ ℓ)) ≤
        YMFlow.Lib.Series.powA Q (a / Kg) * Real.exp (-(a / 2 * gL Γ ℓ)) := by
      have h1 := YMFlow.Lib.Series.pow_exp_le Q (show 0 < a / Kg by positivity) hy0
      have e1 : a / Kg * y = a * gL Γ ℓ := by simp only [y]; field_simp
      have e2 : a / Kg / 2 * y = a / 2 * gL Γ ℓ := by simp only [y]; field_simp
      rw [e1, e2] at h1
      exact h1
    have hexp2 : Real.exp (-(a / 2 * gL Γ ℓ)) ≤
        Real.exp (α * b) ^ m * ∏ s, g (ℓ s) := by
      rw [← Real.exp_nat_mul]
      simp only [g]
      rw [← Real.exp_sum, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : ∑ s, -(α * (pdist (ℓ s).1.1 0 : ℝ)) ≥ ∑ s, -(α * ((pdist (ℓ s).1.1 (ℓ ⟨0, h⟩).1.1 : ℝ) + b)) :=
        Finset.sum_le_sum fun s _ => by nlinarith [hsx s]
      have h2 : ∑ s, -(α * ((pdist (ℓ s).1.1 (ℓ ⟨0, h⟩).1.1 : ℝ) + b)) =
          -(α * ∑ s, (pdist (ℓ s).1.1 (ℓ ⟨0, h⟩).1.1 : ℝ)) - (m : ℝ) * (α * b) := by
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have h3 : α * ∑ s, (pdist (ℓ s).1.1 (ℓ ⟨0, h⟩).1.1 : ℝ) ≤ a / 2 * gL Γ ℓ := by
        calc α * ∑ s, (pdist (ℓ s).1.1 (ℓ ⟨0, h⟩).1.1 : ℝ) ≤ α * (Kg * gL Γ ℓ) :=
              mul_le_mul_of_nonneg_left hd hα.le
          _ = a / 2 * gL Γ ℓ := by simp only [α]; field_simp
      linarith
    have hcoef : |coefProdN (gF Vf Lf Γ ℓ) j| ≤
        ((j + 1) ^ (n + m) : ℕ) • (C * (1 + gP ℓ) ^ Q * Real.exp (-(a * gL Γ ℓ))) := by
      unfold coefProdN
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine le_trans (Finset.sum_le_card_nsmul _ _ (C * (1 + gP ℓ) ^ Q * Real.exp (-(a * gL Γ ℓ)))
        fun c _ => ?_) (le_of_eq ?_)
      · split_ifs
        · rw [Finset.abs_prod]; exact hP c ℓ
        · rw [abs_zero]
          exact mul_nonneg (mul_nonneg hC (pow_nonneg (by linarith [gP_nonneg ℓ]) _)) (Real.exp_pos _).le
      · have h1 : (Finset.univ : Finset (Fin n ⊕ Fin m → Fin (j + 1))).card = (j + 1) ^ (n + m) := by
          rw [Finset.card_univ, Fintype.card_fun]; simp
        convert congrArg (fun x : ℕ => x • (C * (1 + gP ℓ) ^ Q * Real.exp (-(a * gL Γ ℓ)))) h1 using 3
        exact congrArg (fun I => @Finset.univ (Fin n ⊕ Fin m → Fin (j + 1)) I) (Subsingleton.elim _ _)
    rw [nsmul_eq_mul] at hcoef
    refine hcoef.trans ?_
    have hnc : 0 ≤ nc := Nat.cast_nonneg _
    have hE := Real.exp_pos (-(a * gL Γ ℓ))
    calc nc * (C * (1 + gP ℓ) ^ Q * Real.exp (-(a * gL Γ ℓ)))
        ≤ nc * (C * ((1 + B) ^ Q * (1 + y) ^ Q) * Real.exp (-(a * gL Γ ℓ))) := by
          gcongr
      _ = nc * (C * (1 + B) ^ Q * ((1 + y) ^ Q * Real.exp (-(a * gL Γ ℓ)))) := by ring
      _ ≤ nc * (C * (1 + B) ^ Q * (YMFlow.Lib.Series.powA Q (a / Kg) * Real.exp (-(a / 2 * gL Γ ℓ)))) := by
          gcongr
      _ ≤ nc * (C * (1 + B) ^ Q * (YMFlow.Lib.Series.powA Q (a / Kg) *
            (Real.exp (α * b) ^ m * ∏ s, g (ℓ s)))) := by
          have := YMFlow.Lib.Series.powA_nonneg Q (show 0 < a / Kg by positivity)
          gcongr
      _ = nc * Cf * ∏ s, g (ℓ s) := by simp only [Cf]; ring
  · rw [abs_zero]
    have := Finset.prod_nonneg fun s (_ : s ∈ Finset.univ) => hg0 (ℓ s)
    have hnc : 0 ≤ nc := Nat.cast_nonneg _
    positivity

end YMFlow.M3.Proofs.FieldEnergyS
