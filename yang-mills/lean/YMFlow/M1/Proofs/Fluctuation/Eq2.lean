module

public import YMFlow.M1.Proofs.Fluctuation.Shift
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.Lib.Torus.Torus01
public import YMFlow.M1.Proofs.Fluctuation.Four
import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc13

/-!
# (e.pij) and the symbol equation of `K'` (helper of Fluctuation)

For finitely supported `B`: `Π X̂ = C_K (T*g)^` with `X = JB`, `g = K'B`, and
`Π(k)ĝ(k) = Π(k)B̂(k) - Π(k) S(k) ĝ(k)` with `S` the conjugated symbol of `C_K`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow Matrix

theorem sum_mulVec' {ι : Type} (s : Finset ι) (M : ι → Matrix Dir Dir ℂ) (v : Dir → ℂ) :
    (∑ z ∈ s, M z) *ᵥ v = ∑ z ∈ s, M z *ᵥ v := by
  funext i
  simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem That_ct_mulVec (b r j : ℕ) (q : Dir → ℂ) (v : Dir → ℂ) :
    (That b r j q)ᴴ *ᵥ v = fun i => star (That b r j q i i) * v i := by
  funext i
  simp [That, diagonal_conjTranspose, mulVec_diagonal]

theorem L1.grad {φ : Pt ℤ → ℝ} (hφ : Summable fun x => |φ x|) : L1 (grad φ) := by
  have h1 : Summable fun e : Link ℤ => |φ e.1| :=
    (summable_prod_of_nonneg (fun _ => abs_nonneg _)).2
      ⟨fun _ => Summable.of_finite, by simpa using hφ.mul_left 4⟩
  have h2 : Summable fun e : Link ℤ => |φ (e.1 + unit e.2)| := by
    refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).2 ⟨fun _ => Summable.of_finite, ?_⟩
    simp only [tsum_fintype]
    exact summable_sum fun i _ => hφ.comp_injective (add_left_injective (unit i))
  refine (h2.add h1).of_nonneg_of_le (fun _ => abs_nonneg _) fun e => ?_
  simp only [YMFlow.grad, Link.tgt]
  exact abs_sub _ _

theorem smul_fineMom' {b : ℕ} (hb : Odd b) (z : Pt ℤ) (k : Dir → ℝ) :
    ((b : ℝ) ^ 1) • fineMom b 1 k z = k + fun α => 2 * Real.pi * (z α : ℝ) := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.pos.ne'
  funext α
  simp only [fineMom, Pi.smul_apply, Pi.add_apply, smul_eq_mul, pow_one]
  field_simp

theorem centred_abs {b : ℕ} (hb : Odd b) {z : Pt ℤ} (hz : z ∈ centredCube b) (α : Dir) :
    2 * |(z α : ℝ)| + 1 ≤ b := by
  obtain ⟨c, rfl⟩ := hb
  have h := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hz α)
  have hc : (((2 * c + 1 : ℕ) : ℤ) - 1) / 2 = c := by push_cast; omega
  rw [hc] at h
  have : |z α| ≤ (c : ℤ) := abs_le.2 h
  have : |(z α : ℝ)| ≤ (c : ℝ) := by exact_mod_cast this
  push_cast
  linarith

theorem fineMom_mem {b : ℕ} (hb : Odd b) {k : Dir → ℝ} (hk : k ∈ kbox) {z : Pt ℤ}
    (hz : z ∈ centredCube b) : fineMom b 1 k z ∈ kbox := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb.pos
  have hpi := Real.pi_pos
  refine Set.mem_Icc.2 ⟨fun α => ?_, fun α => ?_⟩ <;>
  · have h1 := (Set.mem_Icc.1 hk).1 α
    have h2 := (Set.mem_Icc.1 hk).2 α
    have h3 := centred_abs hb hz α
    have h4 := abs_le.1 (le_refl |(z α : ℝ)|)
    simp only [fineMom, pow_one] at h1 h2 ⊢
    first
    | rw [le_div_iff₀ hb0]; nlinarith [abs_nonneg (z α : ℝ), neg_abs_le (z α : ℝ), le_abs_self (z α : ℝ)]
    | rw [div_le_iff₀ hb0]; nlinarith [abs_nonneg (z α : ℝ), neg_abs_le (z α : ℝ), le_abs_self (z α : ℝ)]

theorem fineMom_ne {b : ℕ} (hb : Odd b) {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0) (z : Pt ℤ) :
    fineMom b 1 k z ≠ 0 := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb.pos
  have hpi := Real.pi_pos
  intro h
  apply hk0
  funext α
  have h1 := congrFun h α
  simp only [fineMom, pow_one, Pi.zero_apply, div_eq_zero_iff] at h1
  have h2 : k α = -(2 * Real.pi * (z α : ℝ)) := by
    rcases h1 with h1 | h1
    · linarith
    · exact absurd h1 (by exact_mod_cast hb.pos.ne')
  have hlo := (Set.mem_Icc.1 hk).1 α
  have hhi := (Set.mem_Icc.1 hk).2 α
  simp only at hlo hhi
  have hz : z α = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (z α : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · have : (1 : ℝ) ≤ z α := by exact_mod_cast hgt
      nlinarith
  rw [h2, hz]
  simp

theorem ellC_one (b : ℕ) : (ellC b 1)⁻¹ ^ 4 = ((b : ℂ) ^ 4)⁻¹ := by
  simp [ellC, inv_pow]

theorem fourier_Tt_fine {b : ℕ} (hb : Odd b) (r : ℕ) (hPW : Symbols.PlaneWave b r 1)
    {g : Field ℤ ℝ} (hg : L1 g) (k : Dir → ℝ) (z : Pt ℤ) :
    fourierField ((Tker b r).transpose.act g) (fineMom b 1 k z) =
      (That b r 1 (realK (fineMom b 1 k z)))ᴴ *ᵥ fourierField g k := by
  funext i
  rw [fourier_Tt b r hPW hg, smul_fineMom' hb, fourier_add_int, That_ct_mulVec]

namespace Setup

variable {p : BlockParams} {K : Kern} (D : Setup p K) (G : Lib.Misc.KData K)

include G in
theorem res_grad (hg : TbGrad p) (φ : Pt ℤ →₀ ℝ) : D.res (grad ⇑φ) (memℓ2_grad φ) = 0 := by
  set ψ := barFin D.hb φ
  have h1 := (YMFlow.M1.Fluctuation.KData.stepInf_le G) p D.hb hg (grad ⇑φ) (memℓ2_grad φ) _ (memℓ2_grad ψ)
  have hT : p.Tb (grad ⇑ψ) = grad ⇑φ := by
    rw [hg]
    show grad (fun y => Lib.Misc.bar p.b ⇑φ (coarseZ p.b y)) = _
    simp only [bar_coarse D.hb]
  have h2 : stepEnergy p K (grad ⇑φ) (grad ⇑ψ) = 0 := by
    unfold stepEnergy
    rw [hT, sub_self, (YMFlow.M1.Fluctuation.KData.pair_eq G) _ (memℓ2_grad ψ), (YMFlow.M1.Fluctuation.KData.op_grad G), inner_zero_right]
    simp [l2sq]
  rw [h2, ← D.stepEnergy_jB _ (memℓ2_grad φ), (YMFlow.M1.Fluctuation.KData.energy_eq' G) p D.hb _ (memℓ2_grad φ)] at h1
  have h3 := (YMFlow.M1.Fluctuation.KData.op_nonneg G) (D.jB (grad ⇑φ) (memℓ2_grad φ))
  have h4 : ‖D.res (grad ⇑φ) (memℓ2_grad φ)‖ ^ 2 ≤ 0 := by
    have : Lib.Misc.ofF (grad ⇑φ) (memℓ2_grad φ) - TopP p D.hb (D.jB (grad ⇑φ) (memℓ2_grad φ)) =
      D.res (grad ⇑φ) (memℓ2_grad φ) := rfl
    rw [this] at h1
    linarith
  exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1
    (le_antisymm h4 (sq_nonneg _)))

include D G in
theorem prime_vog (hg : TbGrad p) : (K.prime p).VanishesOnGrad := by
  intro φ e
  have h := congrFun (D.act_prime (grad ⇑φ) (memℓ2_grad φ)) e
  rw [show Lib.Misc.ofF (grad ⇑φ) (memℓ2_grad φ) - D.Top (D.jB (grad ⇑φ) (memℓ2_grad φ)) =
    D.res (grad ⇑φ) (memℓ2_grad φ) from rfl, D.res_grad G hg φ] at h
  simp only [Kern.act, smul_eq_mul] at h
  rw [show ((0 : Lib.Misc.LL) : Link ℤ → ℝ) e = 0 from rfl] at h
  rw [← h]
  refine tsum_congr fun f => ?_
  rw [gradFin_apply]

include G in
/-- (e.pij) for `X = JB`, `g = K'B`. -/
theorem pij (hg : TbGrad p) (hF : _root_.YMFlow.Facts.Fourier.L1Stmt) (hTI : K.TransInv)
    (hLeg : ∀ q ∈ kbox, q ≠ 0 → K.transInv q * K.symbolK q = piK q) (B : Field ℤ ℝ) (hB : Memℓ2 B)
    (hB1 : L1 B) (q : Dir → ℝ) (hq : q ∈ kbox) (hq0 : q ≠ 0) :
    piK q *ᵥ fourierField ⇑(D.jB B hB) q =
      K.transInv q *ᵥ fourierField ((Tker p.b p.r).transpose.act ⇑(D.res B hB)) q := by
  have hX := D.L1_jB B hB hB1
  have hc := (hF _ hX).2.2 K hTI ⟨G.S, G.row⟩ q
  rw [D.kact_jB G hg] at hc
  rw [hc, mulVec_mulVec, hLeg q hq hq0]

end Setup

end YMFlow.M1.Fluctuation
