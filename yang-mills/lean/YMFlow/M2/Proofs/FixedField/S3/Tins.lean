module

public import YMFlow.M2.Proofs.FixedField.S3.Tz
public import YMFlow.M2.Proofs.FixedField.S3.PhiVal
public import YMFlow.M2.Proofs.FixedField.S3.GC

/-!
# l.fixedfield, helper: `ins_n(T) = (1 - Q'𝒥)_n`

The insertion of `A^{(1)}` into the Schur complement `T(e^B) = Tz(U_*(e^B), e^B, 𝒞(e^B))` (`ins_GC`) is the Taylor coefficient
of `t ↦ Tz(Ũ^{(t)}, U^{(t)}, Σ_k t^k ins_k(𝒞))`; near `t = 0` this is `δ - Σ_q ⟨u,Q'⟩ c_q ⟨u',Q'⟩` (`Tz_mag`), and the
Leibniz rule and `ins(𝒞) = Cop` give the entries `qJ_apply` of `1 - Q'𝒥` (`ins_T`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Set

open YMFlow.Lib.Misc (taylorCoeff_congr)
open YMFlow.Lib.Taylor (contDiffAt_qD link_one qPrime_apply taylorCoeff_sub_CriticalField)
open YMFlow.Lib.Torus (taylorCoeff_fun_sum)

namespace YMFlow.M2.Proofs.FixedField.S3

open YMFlow S2

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- `⟨u_α, Q'_f(u_{p} at the link of p in the cell z)⟩` along `(Ũ^{(t)}, U^{(t)})`. -/
def Aq (K : Construction N ε) (X : Lie N) (f : Link ℤ) (α : LieIdx N) (z : Pt ℤ) (p : FreeIdx K.b N) (t : ℝ) : ℝ :=
  inner ℝ (lieBasis N α) (qDerivAt K (magTilde K.b X t) (magField X t) f (p.1.link z) (lieBasis N p.1.2.2))

theorem contDiffAt_Aq (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (X : Lie N) (hX : ‖X‖ = 1)
    (f : Link ℤ) (α : LieIdx N) (z : Pt ℤ) (p : FreeIdx K.b N) (k : ℕ) : ContDiffAt ℝ k (Aq K X f α z p) 0 :=
  contDiffAt_qD K hI X hX f (p.1.link z) (lieBasis N p.1.2.2) (lieBasis N α) k

/-- **`Tz` at `(Ũ^{(t)}, U^{(t)})`** for `t` near `0`. -/
theorem Tz_mag (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (X : Lie N) (hX : ‖X‖ = 1)
    (y y' : Pt ℤ) (a a' : CellIdx 1 N) (cq : Pc K y × Pc K y' → ℝ → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Tz K y y' a a' (magTilde K.b X t) (magField X t) (fun q => cq q t) =
      (if a.link y = a'.link y' then inner ℝ (lieBasis N a.2.2) (lieBasis N a'.2.2) else 0) -
        ∑ q : Pc K y × Pc K y', Aq K X (a.link y) a.2.2 q.1.1.1 q.1.2 t * cq q t *
          Aq K X (a'.link y') a'.2.2 q.2.1.1 q.2.2 t := by
  obtain ⟨t₁, ht₁, hBB⟩ := ΦBB_mag K hI X hX
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, |t| < t₁ := by
    have : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) := by simpa using (continuous_abs.tendsto (0 : ℝ))
    exact this.eventually (gt_mem_nhds ht₁)
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q : Pc K y × Pc K y',
      ΦBa K (a.link y) (lieBasis N a.2.2) (q.1.2.1.link q.1.1.1) (lieBasis N q.1.2.1.2.2)
        (magTilde K.b X t) (magField X t) = -Aq K X (a.link y) a.2.2 q.1.1.1 q.1.2 t :=
    Filter.eventually_all.2 fun q => ΦBa_mag K hI X hX _ _ _ _
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q : Pc K y × Pc K y',
      ΦBa K (a'.link y') (lieBasis N a'.2.2) (q.2.2.1.link q.2.1.1) (lieBasis N q.2.2.1.2.2)
        (magTilde K.b X t) (magField X t) = -Aq K X (a'.link y') a'.2.2 q.2.1.1 q.2.2 t :=
    Filter.eventually_all.2 fun q => ΦBa_mag K hI X hX _ _ _ _
  filter_upwards [hsmall, h1, h2] with t ht h1t h2t
  unfold Tz
  rw [hBB t ht]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [h1t q, h2t q]
  ring

/-- The insertions of `𝒞` at the pairs of `Tz`. -/
def dC {K : Construction N ε} (FI : FreeIx K.b N) (Cst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ)
    (X : Lie N) (z : Pt ℤ) (p : FreeIdx K.b N) (z' : Pt ℤ) (p' : FreeIdx K.b N) (k : ℕ) : ℝ :=
  taylorInsert (coarseChart (fun V => Cst V (FI.e (z, p)) (FI.e (z', p'))) 1) (magA1 X) k

theorem ite_sum_zero {ι : Type} (p : Prop) [Decidable p] (s : Finset ι) (f : ι → ℝ) :
    (if p then ∑ x ∈ s, f x else 0) = ∑ x ∈ s, if p then f x else 0 := by
  split_ifs <;> simp

/-- The scalar regrouping. -/
theorem regroup_scalar (Q C Q' : ℕ → ℝ) (n : Fin 3) :
    (∑ i : Fin 3, ∑ j : Fin 3, if (i : ℕ) + j = n then
        Q i * ∑ k : Fin 3, ∑ l : Fin 3, if (k : ℕ) + l = j then C k * Q' l else 0 else 0) =
      ∑ i ∈ Finset.range ((n : ℕ) + 1), Q i * ∑ k ∈ Finset.range ((n : ℕ) - i + 1), C k * Q' ((n : ℕ) - i - k) := by
  fin_cases n <;> simp [Fin.sum_univ_three, Finset.sum_range_succ]

theorem swap_ij {ι : Type} (s : Finset ι) (c : Fin 3 → Fin 3 → Prop) [∀ i j, Decidable (c i j)]
    (F : Fin 3 → Fin 3 → ι → ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, if c i j then ∑ x ∈ s, F i j x else 0) =
      ∑ x ∈ s, ∑ i : Fin 3, ∑ j : Fin 3, if c i j then F i j x else 0 := by
  calc _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ x ∈ s, (if c i j then F i j x else 0) := by simp only [ite_sum_zero]
    _ = ∑ i : Fin 3, ∑ x ∈ s, ∑ j : Fin 3, (if c i j then F i j x else 0) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem swap_ij_mul {ι : Type} (s : Finset ι) (c : Fin 3 → Fin 3 → Prop) [∀ i j, Decidable (c i j)]
    (a : Fin 3 → ℝ) (F : Fin 3 → Fin 3 → ι → ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, if c i j then a i * ∑ x ∈ s, F i j x else 0) =
      ∑ x ∈ s, ∑ i : Fin 3, ∑ j : Fin 3, if c i j then a i * F i j x else 0 := by
  simp only [Finset.mul_sum]
  exact swap_ij s c fun i j x => a i * F i j x

theorem sum_coe_prod {α : Type} [Fintype α] (Z : Finset (Pt ℤ)) (F : Pt ℤ → α → ℝ) :
    ∑ q : ↥Z × α, F q.1 q.2 = ∑ z ∈ Z, ∑ a, F z a := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_coe_sort Z (fun z => ∑ a, F z a)

/-- **The regrouping of the sums.** -/
theorem sum_regroup {P P' : Type} [Fintype P] [Fintype P'] (Z Z' : Finset (Pt ℤ))
    (Q : ℕ → Pt ℤ → P → ℝ) (C : ℕ → Pt ℤ → P → Pt ℤ → P' → ℝ) (Q' : ℕ → Pt ℤ → P' → ℝ) (n : Fin 3) :
    (∑ i : Fin 3, ∑ j : Fin 3, if (i : ℕ) + j = n then
        ∑ z ∈ Z, ∑ p, Q i z p *
          ∑ k : Fin 3, ∑ l : Fin 3, if (k : ℕ) + l = j then
            ∑ z' ∈ Z', ∑ p', C k z p z' p' * Q' l z' p' else 0
      else 0) =
      ∑ q : (↥Z × P) × (↥Z' × P'), ∑ i ∈ Finset.range ((n : ℕ) + 1), Q i q.1.1.1 q.1.2 *
        ∑ k ∈ Finset.range ((n : ℕ) - i + 1), C k q.1.1.1 q.1.2 q.2.1.1 q.2.2 * Q' ((n : ℕ) - i - k) q.2.1.1 q.2.2 := by
  have hM : ∀ (j : Fin 3) (z : Pt ℤ) (p : P),
      (∑ k : Fin 3, ∑ l : Fin 3, if (k : ℕ) + l = j then ∑ z' ∈ Z', ∑ p', C k z p z' p' * Q' l z' p' else 0) =
        ∑ z' ∈ Z', ∑ p', ∑ k : Fin 3, ∑ l : Fin 3, if (k : ℕ) + l = j then C k z p z' p' * Q' l z' p' else 0 := by
    intro j z p
    rw [swap_ij Z' (fun k l => (k : ℕ) + l = j) (fun k l z' => ∑ p', C k z p z' p' * Q' l z' p')]
    refine Finset.sum_congr rfl fun z' _ => ?_
    exact swap_ij Finset.univ (fun k l => (k : ℕ) + l = j) (fun k l p' => C k z p z' p' * Q' l z' p')
  simp only [hM]
  rw [swap_ij Z (fun i j => (i : ℕ) + j = n) (fun i j z => ∑ p, Q i z p * ∑ z' ∈ Z', ∑ p',
    ∑ k : Fin 3, ∑ l : Fin 3, if (k : ℕ) + l = j then C k z p z' p' * Q' l z' p' else 0)]
  have hR : (∑ q : (↥Z × P) × (↥Z' × P'), ∑ i ∈ Finset.range ((n : ℕ) + 1), Q i q.1.1.1 q.1.2 *
        ∑ k ∈ Finset.range ((n : ℕ) - i + 1), C k q.1.1.1 q.1.2 q.2.1.1 q.2.2 * Q' ((n : ℕ) - i - k) q.2.1.1 q.2.2) =
      ∑ z ∈ Z, ∑ p, ∑ z' ∈ Z', ∑ p', ∑ i ∈ Finset.range ((n : ℕ) + 1), Q i z p *
        ∑ k ∈ Finset.range ((n : ℕ) - i + 1), C k z p z' p' * Q' ((n : ℕ) - i - k) z' p' := by
    rw [Fintype.sum_prod_type]
    rw [sum_coe_prod Z (fun z p => ∑ y : ↥Z' × P', ∑ i ∈ Finset.range ((n : ℕ) + 1), Q i z p *
        ∑ k ∈ Finset.range ((n : ℕ) - i + 1), C k z p y.1.1 y.2 * Q' ((n : ℕ) - i - k) y.1.1 y.2)]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun p _ => ?_
    exact sum_coe_prod Z' (fun z' p' => ∑ i ∈ Finset.range ((n : ℕ) + 1), Q i z p *
        ∑ k ∈ Finset.range ((n : ℕ) - i + 1), C k z p z' p' * Q' ((n : ℕ) - i - k) z' p')
  rw [hR]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [swap_ij Finset.univ (fun i j => (i : ℕ) + j = n) (fun i j p => Q i z p * ∑ z' ∈ Z', ∑ p',
    ∑ k : Fin 3, ∑ l : Fin 3, if (k : ℕ) + l = j then C k z p z' p' * Q' l z' p' else 0)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [swap_ij_mul Z' (fun i j => (i : ℕ) + j = n) (fun i => Q i z p) (fun i j z' => ∑ p',
    ∑ k : Fin 3, ∑ l : Fin 3, if (k : ℕ) + l = j then C k z p z' p' * Q' l z' p' else 0)]
  refine Finset.sum_congr rfl fun z' _ => ?_
  rw [swap_ij_mul Finset.univ (fun i j => (i : ℕ) + j = n) (fun i => Q i z p) (fun i j p' =>
    ∑ k : Fin 3, ∑ l : Fin 3, if (k : ℕ) + l = j then C k z p z' p' * Q' l z' p' else 0)]
  refine Finset.sum_congr rfl fun p' _ => ?_
  exact regroup_scalar (fun i => Q i z p) (fun k => C k z p z' p') (fun l => Q' l z' p') n

theorem one_apply_cell (n : Fin 3) (y y' : Pt ℤ) (a a' : CellIdx 1 N) :
    (TKernel.one : TKernel (CellIdx 1 N) (CellIdx 1 N)) n y y' a a' =
      if (n : ℕ) = 0 then (if a.link y = a'.link y' then inner ℝ (lieBasis N a.2.2) (lieBasis N a'.2.2) else 0)
        else 0 := by
  have hn : n = 0 ↔ (n : ℕ) = 0 := by
    constructor
    · rintro rfl; rfl
    · intro h; exact Fin.ext h
  unfold TKernel.one
  rw [link_one, link_one, (lieBasis N).inner_eq_ite]
  by_cases h0 : (n : ℕ) = 0
  · have h0' : n = 0 := hn.2 h0
    simp only [h0', true_and]
    by_cases hy : y = y'
    · subst hy
      simp only [if_true, Matrix.one_apply, Prod.mk.injEq, true_and]
      by_cases ha : a = a'
      · subst ha; simp
      · have : ¬ (a.2.1 = a'.2.1 ∧ a.2.2 = a'.2.2) := fun h => ha (by
          refine Prod.ext (Subsingleton.elim _ _) (Prod.ext h.1 h.2))
        rw [if_neg ha]
        by_cases h1 : a.2.1 = a'.2.1
        · rw [if_pos h1, if_neg fun h2 => this ⟨h1, h2⟩]; simp
        · rw [if_neg h1]; simp
    · simp only [hy, if_false, Matrix.zero_apply, Prod.mk.injEq, false_and]; simp
  · have h0' : n ≠ 0 := fun h => h0 (hn.1 h)
    simp [h0', h0]

/-- **`ins_n(T) = (1 - Q'𝒥)_n`.** -/
theorem ins_T {K : Construction N ε} (hI : M2.Image.Stmt N ε K) (hTR : TaylorRules.Stmt N)
    {W0 : LocalAction N c Cj} {r r' : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hexp : ∀ V : SU N, absSU V ≤ r / 2 → expSU (logSU V) = V)
    (hF : CritField.Body K W0 r r') (hB : CritCoeff.Body K W0 r r') (X : Lie N) (hX : ‖X‖ = 1)
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst) (FI : FreeIx K.b N) (hcop : insC FI Cst X = Cop K W0 X)
    (n : Fin 3) (y y' : Pt ℤ) (a a' : CellIdx 1 N) :
    taylorInsert (coarseChart (fun V => Tz K y y' a a' (Ustar V) V
        (fun q => Cst V (πT FI y y' q).1 (πT FI y y' q).2)) 1) (magA1 X) n =
      ((TKernel.one : TKernel (CellIdx 1 N) (CellIdx 1 N)) - (qPrime K X).mul (Jop K W0 X)) n y y' a a' := by
  rw [ins_GC hI hTR hr hr' hexp hF hB X hX hfam (πT FI y y') (STz K y y' a a') (STz' y y' a a')
    (Tz K y y' a a') (fun U U' V V' x hU hV => Tz_local K y y' a a' U U' V V' x hU hV)
    (fun j => contDiffAt_Tz K y y' a a' _ j) n]
  set cq : Pc K y × Pc K y' → ℝ → ℝ := fun q t => ∑ k ∈ Finset.range ((n : ℕ) + 1),
    t ^ k * taylorInsert (coarseChart (fun V => Cst V (πT FI y y' q).1 (πT FI y y' q).2) 1) (magA1 X) k with hcq
  have hval := Tz_mag K hI X hX y y' a a' cq
  rw [taylorCoeff_congr hval]
  have hsm : ∀ q : Pc K y × Pc K y', ContDiffAt ℝ n (fun t => Aq K X (a.link y) a.2.2 q.1.1.1 q.1.2 t * cq q t *
      Aq K X (a'.link y') a'.2.2 q.2.1.1 q.2.2 t) 0 := fun q =>
    ((contDiffAt_Aq K hI X hX _ _ _ _ n).mul (contDiffAt_poly _ _ n)).mul (contDiffAt_Aq K hI X hX _ _ _ _ n)
  rw [taylorCoeff_sub_CriticalField contDiffAt_const (ContDiffAt.sum fun q _ => hsm q), tc_const,
    taylorCoeff_fun_sum _ fun q _ => hsm q]
  have htr : ∀ q : Pc K y × Pc K y', taylorCoeff n (fun t => Aq K X (a.link y) a.2.2 q.1.1.1 q.1.2 t * cq q t *
      Aq K X (a'.link y') a'.2.2 q.2.1.1 q.2.2 t) =
      ∑ i ∈ Finset.range ((n : ℕ) + 1), taylorCoeff i (Aq K X (a.link y) a.2.2 q.1.1.1 q.1.2) *
        ∑ k ∈ Finset.range ((n : ℕ) - i + 1), dC FI Cst X q.1.1.1 q.1.2 q.2.1.1 q.2.2 k *
          taylorCoeff ((n : ℕ) - i - k) (Aq K X (a'.link y') a'.2.2 q.2.1.1 q.2.2) := by
    intro q
    rw [tc_triple n (contDiffAt_Aq K hI X hX _ _ _ _ n) (contDiffAt_poly _ _ n) (contDiffAt_Aq K hI X hX _ _ _ _ n)]
    refine Finset.sum_congr rfl fun i hi => ?_
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [tc_poly _ _ _ (by omega)]
    rfl
  simp only [htr]
  -- the kernel side
  show _ = (TKernel.one : TKernel (CellIdx 1 N) (CellIdx 1 N)) n y y' a a' - (qPrime K X).mul (Jop K W0 X) n y y' a a'
  rw [one_apply_cell, qJ_apply, ← hcop]
  congr 1
  have hQ : ∀ (i : Fin 3) (z : Pt ℤ) (p : FreeIdx K.b N),
      qPrime K X i y z a p.1 = taylorCoeff i (Aq K X (a.link y) a.2.2 z p) := fun i z p => by
    rw [qPrime_apply, link_one]; rfl
  have hQ' : ∀ (l : Fin 3) (z' : Pt ℤ) (p' : FreeIdx K.b N),
      qPrime K X l y' z' a' p'.1 = taylorCoeff l (Aq K X (a'.link y') a'.2.2 z' p') := fun l z' p' => by
    rw [qPrime_apply, link_one]; rfl
  simp only [hQ, hQ']
  exact (sum_regroup (Zc K y) (Zc K y') (fun i z p => taylorCoeff i (Aq K X (a.link y) a.2.2 z p))
    (fun k z p z' p' => dC FI Cst X z p z' p' k)
    (fun l z' p' => taylorCoeff l (Aq K X (a'.link y') a'.2.2 z' p')) n).symm

end YMFlow.M2.Proofs.FixedField.S3
