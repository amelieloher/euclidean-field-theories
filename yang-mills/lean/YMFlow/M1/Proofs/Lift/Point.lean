module

public import YMFlow.M1.Proofs.Lift.Bound1
public import YMFlow.M1.Proofs.Lift.BoundT
public import YMFlow.M1.Proofs.Lift.L1
public import YMFlow.M1.Proofs.Lift.Step
public import YMFlow.M1.Statements.Covariance
import YMFlow.Lib.Haar.Haar03
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc30
import YMFlow.Lib.SUChart.SUChart08
import YMFlow.Lib.Torus.Torus06

/-!
# Lift: the pointwise bound on the right side of (e.longlift) (helper of Lift)

`|L_i(k)| ≤ M ℓ³ Σ|B| ∏_α (1 + ℓ|k_α|)⁻³` on `[-π,π]⁴`, `ℓ = b^j`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Lift

open YMFlow Matrix

theorem fourier_fin_le (B : Link ℤ →₀ ℝ) (q : Dir → ℝ) (i : Dir) :
    ‖fourierField (⇑B) q i‖ ≤ ∑ f ∈ B.support, |B f| := by
  have hs : Summable fun e => |(⇑B : Field ℤ ℝ) e| :=
    summable_of_hasFiniteSupport ((B.support.finite_toSet).subset fun e he => by simpa using he)
  have := Lib.Haar.norm_fourierField_le (⇑B) hs q i
  rwa [tsum_eq_sum (s := B.support) (fun e he => by simp [Finsupp.notMem_support_iff.1 he])] at this

/-- The constant of the pointwise bound. -/
def M0 (r : ℕ) (C : ℝ) : ℝ := 64 * (64 * (1 + 16 * C)) * (2 + C * Real.pi ^ 4) * (4 * Real.pi) ^ (4 * r)

theorem M0_nonneg (r : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ M0 r C := by unfold M0; positivity

theorem longlift_bound {p : BlockParams} (hb : 1 ≤ p.b) (hr : 3 ≤ p.r) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ (m : ℕ) (k : Dir → ℝ), hsq k ≠ 0 → ∃ G : Matrix Dir Dir ℂ,
      (Kseq p m).transInv k = piK k * G * piK k ∧
      mnorm (G - ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ C)
    (hK : ∀ (m : ℕ) (k : Dir → ℝ), k ≠ 0 → mnorm ((Kseq p m).symbolK k - symbolK0 k) ≤ C * kEuc k ^ 4)
    (hA : ∀ j, Symbols.Alias p.b p.r j) (m j : ℕ) (B : Link ℤ →₀ ℝ) (k : Dir → ℝ) (hk : k ∈ kbox)
    (hh : hvec (((p.b : ℝ) ^ j) • k) ≠ 0) (i : Dir) :
    ‖_root_.YMFlow.Lift.longlift p m j (⇑B) k i‖ ≤
      M0 p.r C * ((p.b : ℝ) ^ j) ^ 3 * (∑ f ∈ B.support, |B f|) *
        ∏ α, wt ((p.b : ℝ) ^ j) 3 (k α) := by
  set ℓ : ℝ := (p.b : ℝ) ^ j with hℓ
  have hℓ1 : (1 : ℝ) ≤ ℓ := one_le_pow₀ (by exact_mod_cast hb)
  have hcast : ((p.b ^ j : ℕ) : ℝ) = ℓ := by push_cast; rfl
  have hq : hvec k ≠ 0 := fun h0 => hh (by
    have := hvec_nsmul_zero (p.b ^ j) k h0
    rwa [hcast] at this)
  have hqs : hsq k ≠ 0 := Lib.SUChart.hsq_ne_of_hvec_ne hq
  have hpos : 0 < hsq k := lt_of_le_of_ne (Lib.Misc.hsq_nonneg k) (Ne.symm hqs)
  set S : ℝ := ∑ f ∈ B.support, |B f| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set q : Dir → ℝ := ℓ • k with hqdef
  have hsqq : hsq q ≤ ℓ ^ 2 * hsq k := by
    have := hsq_nsmul_le (p.b ^ j) k
    rwa [hcast] at this
  have mK : mnorm ((Kseq p (m + j)).symbolK q) ≤ (2 + C * Real.pi ^ 4) * (ℓ ^ 2 * hsq k) :=
    (mnorm_symbolK_le hC (hK (m + j)) q hh).trans
      (mul_le_mul_of_nonneg_left hsqq (by positivity))
  have mC : mnorm ((Kseq p m).transInv k) ≤ 64 * (1 + 16 * C) / hsq k :=
    mnorm_transInv_le (hT m) k hqs
  have mT : mnorm (That p.b p.r j (realK k))ᴴ ≤ (4 * Real.pi) ^ (4 * p.r) * ℓ * ∏ α, wt ℓ 3 (k α) :=
    (Lib.Misc.mnorm_ct _).trans (mnorm_That_le hb hr (hA j) k hk)
  have hP : 0 ≤ ∏ α, wt ℓ 3 (k α) := Finset.prod_nonneg fun α _ => wt_nonneg (by linarith) _ _
  have v1 : ∀ l, ‖fourierField (⇑B) q l‖ ≤ S := fun l => fourier_fin_le B q l
  have mK0 := Lib.Torus.mnorm_nonneg ((Kseq p (m + j)).symbolK q)
  have mT0 := Lib.Torus.mnorm_nonneg (That p.b p.r j (realK k))ᴴ
  have mC0 := Lib.Torus.mnorm_nonneg ((Kseq p m).transInv k)
  have v2 := (@Lib.Misc.norm_mulVec_le ((Kseq p (m + j)).symbolK q) _ _ v1)
  have v3 := (@Lib.Misc.norm_mulVec_le (That p.b p.r j (realK k)) ᴴ _ _ (fun l => v2 l))
  have v4 := (@Lib.Misc.norm_mulVec_le ((Kseq p m).transInv k) _ _ (fun l => v3 l) i)
  unfold _root_.YMFlow.Lift.longlift
  refine v4.trans ?_
  have e1 : 4 * mnorm ((Kseq p m).transInv k) * (4 * mnorm (That p.b p.r j (realK k))ᴴ *
      (4 * mnorm ((Kseq p (m + j)).symbolK q) * S)) =
      64 * mnorm ((Kseq p m).transInv k) * mnorm (That p.b p.r j (realK k))ᴴ *
        mnorm ((Kseq p (m + j)).symbolK q) * S := by ring
  rw [e1]
  have e2 : 64 * (64 * (1 + 16 * C) / hsq k) * ((4 * Real.pi) ^ (4 * p.r) * ℓ * ∏ α, wt ℓ 3 (k α)) *
      ((2 + C * Real.pi ^ 4) * (ℓ ^ 2 * hsq k)) * S = M0 p.r C * ℓ ^ 3 * S * ∏ α, wt ℓ 3 (k α) := by
    unfold M0; field_simp
  rw [← e2]
  gcongr

end YMFlow.M1.Lift

end
