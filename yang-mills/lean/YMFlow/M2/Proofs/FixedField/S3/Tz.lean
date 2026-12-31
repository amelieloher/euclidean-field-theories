module

public import YMFlow.M2.Proofs.FixedField.S3.QJ
public import YMFlow.M2.Proofs.FixedField.S3.Phi2

/-!
# l.fixedfield, helper: the Schur complement `T = Φ_BB - Φ_Ba x Φ_aB` on `ℤ⁴`

`Tz K y y' a a' U V x`: for the coarse coordinates `(y,a)`, `(y',a')` (links `f = a.link y`, `f' = a'.link y'`, directions
`u_α`, `u_{α'}`), `δ_{ff'}Φ_BB - Σ_{q} Φ_Ba(f; q₁) x_q Φ_Ba(f'; q₂)`, the sum over the free coordinates of the cells
`Zc y`, `Zc y'`. It reads `U` on the boxes of `f, f'` and `V` at `f, f'` (`Tz_local`), and is `C^∞` at the flat field in
logarithmic coordinates, jointly with `x` (`contDiffAt_Tz`). Taylor algebra: `tc_poly`, `tc_triple`, `tc_const`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Set

open YMFlow.Lib.Taylor (taylorCoeff_pow_mul)
open YMFlow.Lib.Torus (taylorCoeff_fun_sum)

namespace YMFlow.M2.Proofs.FixedField.S3

open YMFlow S2

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The free coordinates `(z, p)` of the cells near the coarse point `y`. -/
abbrev Pc (K : Construction N ε) (y : Pt ℤ) : Type := ↥(Zc K y) × FreeIdx K.b N

/-- **The Schur complement** `δ_{ff'}Φ_BB - Φ_Ba x Φ_aB` at `(U, V)`. -/
def Tz (K : Construction N ε) (y y' : Pt ℤ) (a a' : CellIdx 1 N) (U V : Field ℤ (SU N))
    (x : Pc K y × Pc K y' → ℝ) : ℝ :=
  (if a.link y = a'.link y' then ΦBB K (a.link y) (lieBasis N a.2.2) (lieBasis N a'.2.2) U V else 0) -
    ∑ q : Pc K y × Pc K y',
      ΦBa K (a.link y) (lieBasis N a.2.2) (q.1.2.1.link q.1.1.1) (lieBasis N q.1.2.1.2.2) U V * x q *
        ΦBa K (a'.link y') (lieBasis N a'.2.2) (q.2.2.1.link q.2.1.1) (lieBasis N q.2.2.1.2.2) U V

/-- The pairs of free links of the coordinates of `Tz`. -/
def πT {K : Construction N ε} (FI : FreeIx K.b N) (y y' : Pt ℤ) (q : Pc K y × Pc K y') :
    FreeLinkZ K.b N × FreeLinkZ K.b N :=
  (FI.e (q.1.1.1, q.1.2), FI.e (q.2.1.1, q.2.2))

/-- The fine links read by `Tz`. -/
def STz (K : Construction N ε) (y y' : Pt ℤ) (a a' : CellIdx 1 N) : Finset (Link ℤ) :=
  boxF K (a.link y) ∪ boxF K (a'.link y')

/-- The coarse links read by `Tz`. -/
def STz' (y y' : Pt ℤ) (a a' : CellIdx 1 N) : Finset (Link ℤ) := {a.link y, a'.link y'}

theorem Tz_local (K : Construction N ε) (y y' : Pt ℤ) (a a' : CellIdx 1 N) (U U' V V' : Field ℤ (SU N))
    (x : Pc K y × Pc K y' → ℝ) (hU : ∀ e ∈ STz K y y' a a', U e = U' e) (hV : ∀ f ∈ STz' y y' a a', V f = V' f) :
    Tz K y y' a a' U V x = Tz K y y' a a' U' V' x := by
  have hU1 : ∀ l ∈ boxF K (a.link y), U l = U' l := fun l hl => hU l (Finset.mem_union_left _ hl)
  have hU2 : ∀ l ∈ boxF K (a'.link y'), U l = U' l := fun l hl => hU l (Finset.mem_union_right _ hl)
  have hV1 : V (a.link y) = V' (a.link y) := hV _ (by simp [STz'])
  have hV2 : V (a'.link y') = V' (a'.link y') := hV _ (by simp [STz'])
  unfold Tz
  rw [ΦBB_local K _ _ _ U U' V V' hU1 hV1]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [ΦBa_local K _ _ _ _ U U' V V' hU1 hV1, ΦBa_local K _ _ _ _ U U' V V' hU2 hV2]

/-- `Φ_Ba` in logarithmic coordinates. -/
def ΦBaL (K : Construction N ε) (S S' : Finset (Link ℤ)) (f : Link ℤ) (u : Lie N) (e : Link ℤ) (Y : Lie N)
    (w : (S → Lie N) × (S' → Lie N)) : ℝ :=
  ΦBa K f u e Y (expMul (extendZero S w.1) 1) (expMul (extendZero S' w.2) 1)

/-- `Tz` in logarithmic coordinates. -/
def TzL (K : Construction N ε) (y y' : Pt ℤ) (a a' : CellIdx 1 N)
    (abx : ((STz K y y' a a' → Lie N) × (STz' y y' a a' → Lie N)) × (Pc K y × Pc K y' → ℝ)) : ℝ :=
  Tz K y y' a a' (expMul (extendZero (STz K y y' a a') abx.1.1) 1)
    (expMul (extendZero (STz' y y' a a') abx.1.2) 1) abx.2

theorem TzL_eq (K : Construction N ε) (y y' : Pt ℤ) (a a' : CellIdx 1 N)
    (abx : ((STz K y y' a a' → Lie N) × (STz' y y' a a' → Lie N)) × (Pc K y × Pc K y' → ℝ)) :
    TzL K y y' a a' abx =
      (if a.link y = a'.link y' then
        ΦBB K (a.link y) (lieBasis N a.2.2) (lieBasis N a'.2.2) (expMul (extendZero (STz K y y' a a') abx.1.1) 1)
          (expMul (extendZero (STz' y y' a a') abx.1.2) 1) else 0) -
      ∑ q : Pc K y × Pc K y',
        ΦBaL K _ _ (a.link y) (lieBasis N a.2.2) (q.1.2.1.link q.1.1.1) (lieBasis N q.1.2.1.2.2) abx.1 * abx.2 q *
          ΦBaL K _ _ (a'.link y') (lieBasis N a'.2.2) (q.2.2.1.link q.2.1.1) (lieBasis N q.2.2.1.2.2) abx.1 := rfl

theorem contDiffAt_fst_comp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : E → ℝ} {j : ℕ} (hg : ContDiffAt ℝ j g 0) (x₀ : F) :
    ContDiffAt ℝ j (fun p : E × F => g p.1) (0, x₀) :=
  ContDiffAt.comp (g := g) (f := fun p : E × F => p.1) (0, x₀) hg contDiffAt_fst

theorem contDiffAt_Tz (K : Construction N ε) (y y' : Pt ℤ) (a a' : CellIdx 1 N) (x₀ : Pc K y × Pc K y' → ℝ)
    (j : ℕ) : ContDiffAt ℝ j (TzL K y y' a a') (0, x₀) := by
  set S := STz K y y' a a'
  set S' := STz' y y' a a'
  have hBa : ∀ (f : Link ℤ) (u : Lie N) (e : Link ℤ) (Y : Lie N),
      ContDiffAt ℝ j (fun abx : ((S → Lie N) × (S' → Lie N)) × (Pc K y × Pc K y' → ℝ) =>
        ΦBaL K S S' f u e Y abx.1) (0, x₀) :=
    fun f u e Y => contDiffAt_fst_comp (contDiffAt_ΦBa K f u e Y S S' j) x₀
  have hBB : ContDiffAt ℝ j (fun abx : ((S → Lie N) × (S' → Lie N)) × (Pc K y × Pc K y' → ℝ) =>
      ΦBB K (a.link y) (lieBasis N a.2.2) (lieBasis N a'.2.2) (expMul (extendZero S abx.1.1) 1)
        (expMul (extendZero S' abx.1.2) 1)) (0, x₀) :=
    contDiffAt_fst_comp (g := fun w : (S → Lie N) × (S' → Lie N) =>
      ΦBB K (a.link y) (lieBasis N a.2.2) (lieBasis N a'.2.2) (expMul (extendZero S w.1) 1)
        (expMul (extendZero S' w.2) 1)) (contDiffAt_ΦBB K _ _ _ S S' j) x₀
  have hx : ∀ q : Pc K y × Pc K y', ContDiffAt ℝ j
      (fun abx : ((S → Lie N) × (S' → Lie N)) × (Pc K y × Pc K y' → ℝ) => abx.2 q) (0, x₀) :=
    fun q => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Pc K y × Pc K y' => ℝ) q).contDiff.comp
      contDiff_snd).contDiffAt
  have hsum : ContDiffAt ℝ j (fun abx : ((S → Lie N) × (S' → Lie N)) × (Pc K y × Pc K y' → ℝ) =>
      ∑ q : Pc K y × Pc K y',
        ΦBaL K S S' (a.link y) (lieBasis N a.2.2) (q.1.2.1.link q.1.1.1) (lieBasis N q.1.2.1.2.2) abx.1 * abx.2 q *
          ΦBaL K S S' (a'.link y') (lieBasis N a'.2.2) (q.2.2.1.link q.2.1.1) (lieBasis N q.2.2.1.2.2) abx.1)
      (0, x₀) := by
    refine ContDiffAt.sum (s := (Finset.univ : Finset (Pc K y × Pc K y'))) (x := ((0 : (S → Lie N) × (S' → Lie N)), x₀))
      (f := fun (q : Pc K y × Pc K y') (abx : ((S → Lie N) × (S' → Lie N)) × (Pc K y × Pc K y' → ℝ)) =>
      ΦBaL K S S' (a.link y) (lieBasis N a.2.2) (q.1.2.1.link q.1.1.1) (lieBasis N q.1.2.1.2.2) abx.1 * abx.2 q *
        ΦBaL K S S' (a'.link y') (lieBasis N a'.2.2) (q.2.2.1.link q.2.1.1) (lieBasis N q.2.2.1.2.2) abx.1)
      fun q _ => ?_
    exact ((hBa _ _ _ _).mul (hx q)).mul (hBa _ _ _ _)
  have e := funext (TzL_eq K y y' a a')
  rw [e]
  by_cases hc : a.link y = a'.link y'
  · simp only [if_pos hc]
    exact hBB.sub hsum
  · simp only [if_neg hc]
    exact contDiffAt_const.sub hsum

/-! ## Taylor algebra -/

theorem contDiffAt_poly (n : ℕ) (d : ℕ → ℝ) (k : ℕ) :
    ContDiffAt ℝ k (fun t : ℝ => ∑ m ∈ Finset.range (n + 1), t ^ m * d m) 0 :=
  ContDiffAt.sum fun m _ => (contDiffAt_id.pow m).mul contDiffAt_const

theorem tc_poly (n k : ℕ) (d : ℕ → ℝ) (hk : k ≤ n) :
    taylorCoeff k (fun t : ℝ => ∑ m ∈ Finset.range (n + 1), t ^ m * d m) = d k := by
  rw [taylorCoeff_fun_sum (Finset.range (n + 1)) (f := fun m t => t ^ m * d m)
    fun m _ => (contDiffAt_id.pow m).mul contDiffAt_const]
  simp only [taylorCoeff_pow_mul]
  rw [Finset.sum_ite_eq]
  simp [Nat.lt_succ_iff.2 hk]

theorem tc_const (n : ℕ) (C : ℝ) : taylorCoeff n (fun _ : ℝ => C) = if n = 0 then C else 0 := by
  have h := taylorCoeff_pow_mul n 0 C
  simp only [pow_zero, one_mul] at h
  exact h

theorem tc_triple {A c B : ℝ → ℝ} (n : ℕ) (hA : ContDiffAt ℝ n A 0) (hc : ContDiffAt ℝ n c 0)
    (hB : ContDiffAt ℝ n B 0) :
    taylorCoeff n (fun t => A t * c t * B t) =
      ∑ i ∈ Finset.range (n + 1), taylorCoeff i A *
        ∑ k ∈ Finset.range (n - i + 1), taylorCoeff k c * taylorCoeff (n - i - k) B := by
  have e : (fun t => A t * c t * B t) = fun t => A t * (c t * B t) := funext fun t => mul_assoc _ _ _
  rw [e, Lib.Misc.taylorCoeff_mul hA (hc.mul hB)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : ((n - i : ℕ) : WithTop ℕ∞) ≤ n := by exact_mod_cast Nat.sub_le n i
  rw [Lib.Misc.taylorCoeff_mul (hc.of_le hle) (hB.of_le hle)]

end YMFlow.M2.Proofs.FixedField.S3
