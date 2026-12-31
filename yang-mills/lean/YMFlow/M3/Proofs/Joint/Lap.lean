module

public import YMFlow.M3.Proofs.Joint.Inv
public import YMFlow.Lib.Resolvent.RX2
public import YMFlow.M3.Proofs.Joint.Mfd
public import YMFlow.Lib.Resolvent.RX1
public import YMFlow.Lib.Critical.Critical08
public import YMFlow.Lib.Taylor.Taylor31
public import YMFlow.Lib.Taylor.Taylor40
public import YMFlow.Lib.Torus.Torus12
public import YMFlow.Lib.Misc.Misc28
public import YMFlow.Lib.Ward.RL2

/-!
# x.joint, clause (3): the gapped inverse of `𝒟∘*𝒟∘`

A function which vanishes on `bℤ⁴` is bounded in `ℓ²` by its differences (`poincare_sum`: the steps to the corner of the
cell, B:406-408). So `𝒟∘*𝒟∘ + (1 - 1∘)` is coercive at `t = 0`, and `gd_inv` gives `(𝒟∘*𝒟∘)⁻¹`, in the class `YMFlow.Lib.Resolvent.Gd` and
commuting with the inversion. Every kernel with `IsGappedLapInv` is this one.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Ward YMFlow.Lib.Taylor

variable {N : ℕ}

/-! ## Functions which vanish on `bℤ⁴` -/

/-- The links which start in the box of radius `n` around `x`. -/
def boxL (x : Pt ℤ) (n : ℕ) : Finset (Link ℤ) :=
  (Fintype.piFinset fun i => Finset.Icc (x i - n) (x i + n)) ×ˢ Finset.univ

theorem mem_boxL {x : Pt ℤ} {n : ℕ} {e : Link ℤ} : e ∈ boxL x n ↔ ∀ i, x i - n ≤ e.1 i ∧ e.1 i ≤ x i + n := by
  simp [boxL, Fintype.mem_piFinset]

/-- The constant of the steps to the corner. -/
def cStep : ℕ → ℝ
  | 0 => 0
  | n + 1 => 2 * cStep n + 2

theorem cStep_nonneg : ∀ n, 0 ≤ cStep n
  | 0 => le_rfl
  | n + 1 => by have := cStep_nonneg n; unfold cStep; positivity

theorem cStep_mono : Monotone cStep := monotone_nat_of_le_succ fun n => by
  have := cStep_nonneg n; show cStep n ≤ 2 * cStep n + 2; linarith

/-- The steps to the corner of the cell. -/
theorem sq_le_steps {b : ℕ} (hb : 1 ≤ b) {u : Pt ℤ → ℝ} (hu : ∀ x, InCoarseZ b x → u x = 0) : ∀ (n : ℕ) (x : Pt ℤ),
    ∑ i, x i % (b : ℤ) = n → u x ^ 2 ≤ cStep n * ∑ e ∈ boxL x n, (u e.tgt - u e.1) ^ 2 := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  intro n
  induction n with
  | zero =>
    intro x hx
    have h0 : ∀ i, x i % (b : ℤ) = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Int.emod_nonneg _ hb'.ne').1 (by simpa using hx) i (Finset.mem_univ i)
    rw [hu x fun i => Int.dvd_of_emod_eq_zero (h0 i)]
    simp [cStep]
  | succ n ih =>
    intro x hx
    obtain ⟨i, hi⟩ : ∃ i, 0 < x i % (b : ℤ) := by
      by_contra h
      push Not at h
      have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => h i
      rw [hx] at this
      push_cast at this
      omega
    set y : Pt ℤ := x - unit i with hy
    have hmod : ∀ j, y j % (b : ℤ) = x j % b - if j = i then 1 else 0 := fun j => by
      simp only [hy, Pi.sub_apply, YMFlow.Lib.Misc.unit_apply]
      by_cases hj : j = i
      · subst hj
        simp only [if_true]
        have h1 := Int.emod_lt_of_pos (x j) hb'
        rw [Int.sub_emod, Int.emod_eq_of_lt (a := 1) (by omega) (by omega)]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      · simp [hj]
    have hsum : ∑ j, y j % (b : ℤ) = n := by
      simp only [hmod, Finset.sum_sub_distrib, hx, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      push_cast; ring
    have htgt : Link.tgt (y, i) = x := by simp [Link.tgt, hy]
    have hsub : boxL y n ⊆ boxL x (n + 1) := fun e he => by
      rw [mem_boxL] at he ⊢
      intro j
      have := he j
      simp only [hy, Pi.sub_apply, YMFlow.Lib.Misc.unit_apply] at this
      push_cast
      split_ifs at this <;> omega
    have hmem : ((y, i) : Link ℤ) ∈ boxL x (n + 1) := by
      rw [mem_boxL]
      intro j
      simp only [hy, Pi.sub_apply, YMFlow.Lib.Misc.unit_apply]
      push_cast
      split_ifs <;> omega
    have h1 := ih y hsum
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun e : Link ℤ => (u e.tgt - u e.1) ^ 2) hsub
      fun _ _ _ => sq_nonneg _
    have h3 := Finset.single_le_sum (f := fun e : Link ℤ => (u e.tgt - u e.1) ^ 2) (fun _ _ => sq_nonneg _) hmem
    simp only [htgt] at h3
    have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 (cStep_nonneg n))
    have e1 : cStep (n + 1) = 2 * cStep n + 2 := rfl
    rw [e1]
    nlinarith [sq_nonneg (u x - 2 * u y)]

/-- The constant of the Poincaré inequality. -/
def cPoi (b : ℕ) : ℝ := cStep (4 * b) * (2 * (4 * b : ℕ) + 1) ^ 4

theorem cPoi_nonneg (b : ℕ) : 0 ≤ cPoi b := mul_nonneg (cStep_nonneg _) (by positivity)

/-- **The Poincaré inequality for the internal functions.** -/
theorem poincare_sum {b : ℕ} (hb : 1 ≤ b) {u : Pt ℤ → ℝ} (hu : ∀ x, InCoarseZ b x → u x = 0) (s : Finset (Pt ℤ))
    {T : Finset (Link ℤ)} (hT : ∀ x ∈ s, boxL x (4 * b) ⊆ T) :
    ∑ x ∈ s, u x ^ 2 ≤ cPoi b * ∑ e ∈ T, (u e.tgt - u e.1) ^ 2 := by
  classical
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have h1 : ∀ x, u x ^ 2 ≤ cStep (4 * b) * ∑ e ∈ boxL x (4 * b), (u e.tgt - u e.1) ^ 2 := fun x => by
    have h0 : 0 ≤ ∑ i, x i % (b : ℤ) := Finset.sum_nonneg fun i _ => Int.emod_nonneg _ hb'.ne'
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
    have hn4 : n ≤ 4 * b := by
      have : ∑ i : Dir, x i % (b : ℤ) ≤ ∑ _i : Dir, (b : ℤ) :=
        Finset.sum_le_sum fun i _ => (Int.emod_lt_of_pos _ hb').le
      rw [hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at this
      simp at this
      omega
    refine (sq_le_steps hb hu n x hn).trans (mul_le_mul (cStep_mono hn4) ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (cStep_nonneg _))
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun _ _ _ => sq_nonneg _
    rw [mem_boxL] at he ⊢
    intro i; have := he i; omega
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [← Finset.mul_sum, cPoi, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (cStep_nonneg _)
  have h2 : ∀ x ∈ s, ∑ e ∈ boxL x (4 * b), (u e.tgt - u e.1) ^ 2 =
      ∑ e ∈ T, if e ∈ boxL x (4 * b) then (u e.tgt - u e.1) ^ 2 else 0 := fun x hx => by
    rw [← Finset.sum_filter]
    congr 1
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hT x hx h, h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h2, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h3 : s.filter (fun x => e ∈ boxL x (4 * b)) ⊆
      Fintype.piFinset fun i => Finset.Icc (e.1 i - (4 * b : ℕ)) (e.1 i + (4 * b : ℕ)) := fun x hx => by
    have := mem_boxL.1 (Finset.mem_filter.1 hx).2
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have := this i; omega
  have h4 := Finset.card_le_card h3
  rw [Fintype.card_piFinset] at h4
  have h5 : ∀ i : Dir, (Finset.Icc (e.1 i - (4 * b : ℕ)) (e.1 i + (4 * b : ℕ))).card = 2 * (4 * b) + 1 := fun i => by
    rw [Int.card_Icc]; omega
  simp only [h5, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h4
  exact_mod_cast h4

/-! ## Coercivity -/

theorem sq_form {ι τ : Type} (s : Finset ι) (T : Finset τ) (A : τ → ι → ℝ) (v : ι → ℝ) :
    ∑ p ∈ s, v p * ∑ q ∈ s, (∑ t ∈ T, A t p * A t q) * v q = ∑ t ∈ T, (∑ p ∈ s, A t p * v p) ^ 2 := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

variable {X : Lie N} {b : ℕ}

open scoped Classical in
theorem ite_entry (x y : Pt ℤ) (γ β : LieIdx N) :
    (if x = y then (1 : LieEnd N) else 0) γ β = if ((x, β) : Pt ℤ × LieIdx N) = (y, γ) then 1 else 0 := by
  by_cases h1 : x = y <;> by_cases h3 : γ = β <;> simp [h1, h3, Matrix.one_apply, Ne.symm]

open scoped Classical in
/-- `𝒟∘` at `t = 0`. -/
theorem fineD0_entry (e : Link ℤ) (x : Pt ℤ) (γ β : LieIdx N) : fineD b X 0 e x γ β =
    if InCoarseZ b x then 0 else
      (if ((x, β) : Pt ℤ × LieIdx N) = (e.tgt, γ) then 1 else 0) - if ((x, β) : Pt ℤ × LieIdx N) = (e.1, γ) then 1 else 0 := by
  rw [fineD_zero, Dker0_zero]
  by_cases h : InCoarseZ b x
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h, Matrix.sub_apply, ← ite_entry, ← ite_entry]

/-- `𝒟∘*𝒟∘ + (1 - 1∘)`. -/
def Lhat (b : ℕ) (X : Lie N) : TKer N (Pt ℤ) (Pt ℤ) :=
  (fineD b X).adj.mul (fineD b X) + (TKer.one - intOne b)

theorem gd_L (hb : 1 ≤ b) : YMFlow.Lib.Resolvent.Gd X b .fineP .fineP ((fineD b X).adj.mul (fineD b X)) :=
  (Gd.mul (hF := ((Gd.adj (hF := (gd_fineD hb))) hb))) hb (gd_fineD hb)

theorem gd_Lhat (hb : 1 ≤ b) : YMFlow.Lib.Resolvent.Gd X b .fineP .fineP (Lhat b X) :=
  (Gd.add (hF := (gd_L hb))) ((Gd.sub (hF := (gd_one hb .fineP))) (gd_intOne hb))

theorem L0_entry (p q : Pt ℤ × LieIdx N) {T : Finset (Link ℤ)} (hT : ∀ e ∉ T, fineD b X 0 e p.1 = 0) :
    ((fineD b X).adj.mul (fineD b X)) 0 p.1 q.1 p.2 q.2 =
      ∑ t ∈ T ×ˢ (Finset.univ : Finset (LieIdx N)), fineD b X 0 t.1 p.1 t.2 p.2 * fineD b X 0 t.1 q.1 t.2 q.2 := by
  rw [mul_zero_apply, tsum_eq_sum (s := T) fun e he => by
    show (fineD b X 0 e p.1).transpose * _ = 0
    rw [hT e he, Matrix.transpose_zero, Matrix.zero_mul], Matrix.sum_apply, Finset.sum_product]
  exact Finset.sum_congr rfl fun e _ => rfl

open scoped Classical in
theorem Lhat0_entry (p q : Pt ℤ × LieIdx N) {T : Finset (Link ℤ)} (hT : ∀ e ∉ T, fineD b X 0 e p.1 = 0) :
    Lhat b X 0 p.1 q.1 p.2 q.2 =
      ∑ t ∈ T ×ˢ (Finset.univ : Finset (LieIdx N)), fineD b X 0 t.1 p.1 t.2 p.2 * fineD b X 0 t.1 q.1 t.2 q.2 +
        if p = q ∧ InCoarseZ b p.1 then 1 else 0 := by
  show ((fineD b X).adj.mul (fineD b X)) 0 p.1 q.1 p.2 q.2 +
    ((TKer.one : TKer N (Pt ℤ) (Pt ℤ)) 0 p.1 q.1 p.2 q.2 - intOne b 0 p.1 q.1 p.2 q.2) = _
  rw [L0_entry p q hT]
  congr 1
  unfold TKer.one intOne
  obtain ⟨x, α⟩ := p
  obtain ⟨y, β⟩ := q
  by_cases h1 : x = y <;> by_cases h2 : InCoarseZ b x <;> by_cases h3 : α = β <;>
    simp [h1, h2, h3, Matrix.one_apply] <;> simp_all

open scoped Classical in
theorem Lhat0_form (s : Finset (Pt ℤ × LieIdx N)) (v : Pt ℤ × LieIdx N → ℝ) {T : Finset (Link ℤ)}
    (hT : ∀ p ∈ s, ∀ e ∉ T, fineD b X 0 e p.1 = 0) :
    ∑ p ∈ s, v p * ∑ q ∈ s, Lhat b X 0 p.1 q.1 p.2 q.2 * v q =
      ∑ t ∈ T ×ˢ (Finset.univ : Finset (LieIdx N)), (∑ p ∈ s, fineD b X 0 t.1 p.1 t.2 p.2 * v p) ^ 2 +
        ∑ p ∈ s, if InCoarseZ b p.1 then v p ^ 2 else 0 := by
  rw [← sq_form, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_congr rfl fun q _ => by rw [Lhat0_entry p q (hT p hp), add_mul], Finset.sum_add_distrib, mul_add]
  congr 1
  rw [Finset.sum_eq_single p (fun q _ h => by rw [if_neg fun h' => h h'.1.symm, zero_mul]) fun h => absurd hp h]
  by_cases h : InCoarseZ b p.1
  · rw [if_pos ⟨rfl, h⟩, if_pos h]; ring
  · rw [if_neg fun h' => h h'.2, if_neg h]; ring

open scoped Classical in
/-- The internal part of a function of finite support, by colours. -/
def intP (b : ℕ) (s : Finset (Pt ℤ × LieIdx N)) (v : Pt ℤ × LieIdx N → ℝ) (γ : LieIdx N) (x : Pt ℤ) : ℝ :=
  if InCoarseZ b x ∨ (x, γ) ∉ s then 0 else v (x, γ)

theorem fineD0_intP (s : Finset (Pt ℤ × LieIdx N)) (v : Pt ℤ × LieIdx N → ℝ) (e : Link ℤ) (γ : LieIdx N) :
    ∑ p ∈ s, fineD b X 0 e p.1 γ p.2 * v p = intP b s v γ e.tgt - intP b s v γ e.1 := by
  classical
  have h0 : ∀ p ∈ s, fineD b X 0 e p.1 γ p.2 * v p =
      (if p = (e.tgt, γ) then (if InCoarseZ b p.1 then 0 else v p) else 0) -
        if p = (e.1, γ) then (if InCoarseZ b p.1 then 0 else v p) else 0 := fun p _ => by
    rw [fineD0_entry]
    by_cases h : InCoarseZ b p.1
    · simp [h]
    · simp only [if_neg h, Prod.mk.eta, sub_mul, ite_mul, one_mul, zero_mul]
  have h1 : ∀ x, (if (x, γ) ∈ s then (if InCoarseZ b x then 0 else v (x, γ)) else 0) = intP b s v γ x := fun x => by
    unfold intP
    by_cases h : InCoarseZ b x <;> by_cases h' : (x, γ) ∈ s <;> simp [h, h']
  rw [Finset.sum_congr rfl h0, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', h1, h1]

theorem coer_Lhat (hb : 1 ≤ b) : Coer (Lhat b X) (1 + cPoi b)⁻¹ := by
  classical
  intro s v
  set P := s.image Prod.fst
  set T := P.biUnion fun x => boxL x (4 * b) with hTd
  have hT : ∀ x ∈ P, boxL x (4 * b) ⊆ T := fun x hx => Finset.subset_biUnion_of_mem (fun x => boxL x (4 * b)) hx
  have hTz : ∀ p ∈ s, ∀ e ∉ T, fineD b X 0 e p.1 = 0 := fun p hp e he => by
    refine fineD_zero_eq_zero b X e p.1 fun hx => he (hT p.1 (Finset.mem_image_of_mem _ hp) (mem_boxL.2 fun i => ?_))
    have h4 : (4 : ℤ) ≤ (4 * b : ℕ) := by push_cast; omega
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · rw [hx]; omega
    · rw [hx]
      simp only [Link.tgt, Pi.add_apply, YMFlow.Lib.Misc.unit_apply]
      split_ifs <;> omega
  rw [Lhat0_form s v hTz]
  simp only [fineD0_intP]
  rw [Finset.sum_product, Finset.sum_comm]
  have h4 : ∑ γ, ∑ x ∈ P, intP b s v γ x ^ 2 = ∑ p ∈ s, intP b s v p.2 p.1 ^ 2 := by
    rw [Finset.sum_comm, ← Finset.sum_product']
    symm
    refine Finset.sum_subset (f := fun p : Pt ℤ × LieIdx N => intP b s v p.2 p.1 ^ 2)
      (fun p hp => Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩) fun p _ hp => ?_
    simp [intP, hp]
  have h3 : ∑ p ∈ s, v p ^ 2 =
      ∑ γ, ∑ x ∈ P, intP b s v γ x ^ 2 + ∑ p ∈ s, if InCoarseZ b p.1 then v p ^ 2 else 0 := by
    rw [h4, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases h : InCoarseZ b p.1 <;> simp [intP, h, hp]
  have h5 : ∑ γ, ∑ x ∈ P, intP b s v γ x ^ 2 ≤
      cPoi b * ∑ γ, ∑ e ∈ T, (intP b s v γ e.tgt - intP b s v γ e.1) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun γ _ => poincare_sum hb (fun x hx => if_pos (Or.inl hx)) P hT
  have h6 : 0 ≤ ∑ p ∈ s, if InCoarseZ b p.1 then v p ^ 2 else 0 :=
    Finset.sum_nonneg fun p _ => by split_ifs <;> positivity
  have h7 : 0 ≤ ∑ γ, ∑ e ∈ T, (intP b s v γ e.tgt - intP b s v γ e.1) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc := cPoi_nonneg b
  rw [inv_mul_le_iff₀ (by linarith), h3]
  nlinarith [mul_nonneg hc h6]

/-! ## Clause (3) -/

variable {ε : ℝ} (K : Construction N ε)

theorem oneLeb : 1 ≤ K.b := K.b_pos

/-- The gapped inverse with its symmetries. -/
theorem exists_So (hCT : YMFlow.CombesThomas.Stmt) (X : Lie N) : ∃ S, IsGappedLapInv K X S ∧
    YMFlow.Lib.Resolvent.Gd X K.b .fineP .fineP S ∧ S.CommInversion (finePtSites K.b) (finePtSites K.b) := by
  have hb := oneLeb K
  have hD := gd_fineD (X := X) hb
  have hi := gd_intOne (N := N) (X := X) hb
  have h1 := gd_one (N := N) (X := X) hb .fineP
  have hL := gd_L (X := X) hb
  have hLh := gd_Lhat (X := X) hb
  have hii : (intOne K.b : TKer N _ _).mul (intOne K.b) = intOne K.b := YMFlow.Lib.Resolvent.intOne_mul _ fun n x s h => by
    unfold intOne; rw [if_neg fun h' => h'.2.2 h]
  have hDi : (fineD K.b X).mul (intOne K.b) = fineD K.b X := YMFlow.Lib.Resolvent.mul_intOne _ fun n e x h => if_pos h
  have hiD : (intOne K.b).mul (fineD K.b X).adj = (fineD K.b X).adj := by
    have := congrArg TKer.adj hDi
    rwa [YMFlow.Lib.SUChart.adj_mul_Kernels, YMFlow.Lib.Resolvent.intOne_adj] at this
  have hLi : ((fineD K.b X).adj.mul (fineD K.b X)).mul (intOne K.b) = (fineD K.b X).adj.mul (fineD K.b X) := by
    rw [(Gd.assoc (hF := ((Gd.adj (hF := hD)) hb))) hb hD hi, hDi]
  have hiL : (intOne K.b).mul ((fineD K.b X).adj.mul (fineD K.b X)) = (fineD K.b X).adj.mul (fineD K.b X) := by
    rw [← (Gd.assoc (hF := hi)) hb ((Gd.adj (hF := hD)) hb) hD, hiD]
  have hLhi : (Lhat K.b X).mul (intOne K.b) = (fineD K.b X).adj.mul (fineD K.b X) := by
    rw [Lhat, YMFlow.Lib.Resolvent.add_mul_of _ _ _ ((Gd.nn (hF := hL)) hb hi).mulSummable ((Gd.nn (hF := ((Gd.sub (hF := h1)) hi))) hb hi).mulSummable, hLi,
      YMFlow.Lib.Resolvent.sub_mul_of _ _ _ ((Gd.nn (hF := h1)) hb hi).mulSummable ((Gd.nn (hF := hi)) hb hi).mulSummable, YMFlow.Lib.Resolvent.one_mul', hii, sub_self, add_zero]
  have hiLh : (intOne K.b).mul (Lhat K.b X) = (fineD K.b X).adj.mul (fineD K.b X) := by
    rw [Lhat, YMFlow.Lib.Resolvent.mul_addF ((Gd.nn (hF := hi)) hb hL).mulSummable ((Gd.nn (hF := hi)) hb ((Gd.sub (hF := h1)) hi)).mulSummable, hiL,
      YMFlow.Lib.Resolvent.mul_sub_of _ _ _ ((Gd.nn (hF := hi)) hb h1).mulSummable ((Gd.nn (hF := hi)) hb hi).mulSummable, YMFlow.Lib.Resolvent.mul_one', hii, sub_self, add_zero]
  have hs : (Lhat K.b X).adj = Lhat K.b X := by
    have e1 : ((fineD K.b X).adj.mul (fineD K.b X)).adj = (fineD K.b X).adj.mul (fineD K.b X) := YMFlow.Lib.Resolvent.L_adj K X
    have e2 : (TKer.one - intOne K.b : TKer N (Pt ℤ) (Pt ℤ)).adj = TKer.one - intOne K.b :=
      congrArg₂ (fun a b : TKer N (Pt ℤ) (Pt ℤ) => a - b) YMFlow.Lib.Resolvent.adj_one (YMFlow.Lib.Resolvent.intOne_adj K.b)
    exact congrArg₂ (fun a b : TKer N (Pt ℤ) (Pt ℤ) => a + b) e1 e2
  obtain ⟨S, hS, hSa, hLS, hSL⟩ := gd_inv hCT hb (code_fineP hb) hLh hs
    (inv_pos.2 (by linarith [cPoi_nonneg K.b])) (coer_Lhat (X := X) hb)
  have hiS : (intOne K.b).mul S = S.mul (intOne K.b) := by
    calc (intOne K.b).mul S = (S.mul (Lhat K.b X)).mul ((intOne K.b).mul S) := by rw [hSL, YMFlow.Lib.Resolvent.one_mul']
      _ = S.mul (((Lhat K.b X).mul (intOne K.b)).mul S) := by
          rw [(Gd.assoc (hF := hS)) hb hLh ((Gd.mul (hF := hi)) hb hS), (Gd.assoc (hF := hLh)) hb hi hS]
      _ = S.mul ((intOne K.b).mul ((Lhat K.b X).mul S)) := by rw [hLhi, ← hiLh, (Gd.assoc (hF := hi)) hb hLh hS]
      _ = S.mul (intOne K.b) := by rw [hLS, YMFlow.Lib.Resolvent.mul_one']
  have hT := (Gd.mul (hF := hS)) hb hi
  have hci : (intOne K.b : TKer N _ _).CommInversion (finePtSites K.b) (finePtSites K.b) := fun n x x' => by
    show ((1 : ℝ) * 1) • intOne K.b n (-x) (-x') = _
    unfold intOne
    rw [one_mul, one_smul]
    have h : (n = 0 ∧ -x = -x' ∧ ¬ InCoarseZ K.b (-x)) ↔ (n = 0 ∧ x = x' ∧ ¬ InCoarseZ K.b x) := by
      rw [inCoarseZ_neg, neg_inj]
    by_cases h' : n = 0 ∧ x = x' ∧ ¬ InCoarseZ K.b x
    · rw [if_pos h', if_pos (h.2 h')]
    · rw [if_neg h', if_neg fun h'' => h' (h.1 h'')]
  have hcL : (Lhat K.b X).CommInversion (finePtSites K.b) (finePtSites K.b) :=
    Lib.Resolvent.ci_add (ci_mul (κ := .fineP) (κ₀ := .fineL) (κ' := .fineP) (Lib.Resolvent.ci_adj (fineD_inv K.b X)) (fineD_inv K.b X))
      (Lib.Resolvent.ci_sub (ci_one (inv_inv_sites (b := K.b) .fineP) (invSign_sq .fineP)) hci)
  have hcS := ci_of_inv hb hLh hS hcL hLS hSL
  refine ⟨S.mul (intOne K.b), ⟨fun n x x' hx => ?_, hT.dec, ((Gd.nn (hF := hT)) hb hL).mulSummable, ((Gd.nn (hF := hL)) hb hT).mulSummable, ?_, ?_⟩,
    hT, ci_mul (κ := .fineP) (κ₀ := .fineP) (κ' := .fineP) hcS hci⟩
  · rcases hx with hx | hx
    · rw [← hiS]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
      have : ∀ y, intOne (N := N) K.b a x y = 0 := fun y => if_neg fun h => h.2.2 hx
      simp [this]
    · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
      have : ∀ y, intOne (N := N) K.b c y x' = 0 := fun y => if_neg fun h => h.2.2 (h.2.1 ▸ hx)
      simp [this]
  · rw [(Gd.assoc (hF := hS)) hb hi hL, hiL, ← hLhi, ← (Gd.assoc (hF := hS)) hb hLh hi, hSL, YMFlow.Lib.Resolvent.one_mul']
  · rw [← (Gd.assoc (hF := hL)) hb hS hi, ← hiLh, (Gd.assoc (hF := hi)) hb hLh hS, hLS, YMFlow.Lib.Resolvent.mul_one', hii]

/-- Every gapped inverse is covariant and commutes with the inversion. -/
theorem gd_So (hCT : YMFlow.CombesThomas.Stmt) {S : TKer N (Pt ℤ) (Pt ℤ)} (hS : IsGappedLapInv K X S) :
    YMFlow.Lib.Resolvent.Gd X K.b .fineP .fineP S ∧ S.CommInversion (finePtSites K.b) (finePtSites K.b) := by
  obtain ⟨S', h1, h2, h3⟩ := exists_So K hCT X
  have hw := YMFlow.Lib.Resolvent.wP (N := N) K
  have hl : ∀ {S : TKer N (Pt ℤ) (Pt ℤ)}, IsGappedLapInv K X S → S.mul (intOne K.b) = S := fun hS =>
    YMFlow.Lib.Resolvent.mul_intOne _ fun n x x' hx => hS.1 n x x' (Or.inr hx)
  have hr : ∀ {S : TKer N (Pt ℤ) (Pt ℤ)}, IsGappedLapInv K X S → (intOne K.b).mul S = S := fun hS =>
    YMFlow.Lib.Resolvent.intOne_mul _ fun n x x' hx => hS.1 n x x' (Or.inl hx)
  have e : S = S' := by
    have hL : YMFlow.Lib.Resolvent.Loc (finePtSites K.b) (finePtSites K.b) ((fineD K.b X).adj.mul (fineD K.b X)) :=
      (Gd.loc (h := (gd_L (X := X) (oneLeb K))))
    calc S = S.mul (intOne K.b) := (hl hS).symm
      _ = S.mul (((fineD K.b X).adj.mul (fineD K.b X)).mul S') := by rw [h1.2.2.2.2.2]
      _ = (S.mul ((fineD K.b X).adj.mul (fineD K.b X))).mul S' :=
          (YMFlow.Lib.Resolvent.assoc_dlg' hw hw ((YMFlow.Lib.Resolvent.locS hS).rd hw) hL ((YMFlow.Lib.Resolvent.locS h1).cd hw).cg).symm
      _ = S' := by rw [hS.2.2.2.2.1, hr h1]
  rw [e]
  exact ⟨h2, h3⟩

end YMFlow.M3.Proofs.Joint
