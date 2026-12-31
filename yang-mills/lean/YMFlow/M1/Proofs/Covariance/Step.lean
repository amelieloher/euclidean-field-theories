module

public import YMFlow.M1.Proofs.Covariance.TbFin
public import YMFlow.M1.Proofs.Covariance.Gauge
public import YMFlow.M1.Statements.Gauss
import YMFlow.Lib.Misc.Misc07
import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc20
import YMFlow.Lib.SUChart.SUChart06

/-!
# Covariance: consequences of the variational identities of Statement 4.9
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open YMFlow

theorem l2inner_add {f A A' : Field ℤ ℝ} (hf : Summable fun e => |f e|) {H H' : ℝ}
    (hA : ∀ e, |A e| ≤ H) (hA' : ∀ e, |A' e| ≤ H') :
    l2inner f (A + A') = l2inner f A + l2inner f A' := by
  unfold l2inner
  rw [← (summable_mul_bdd hf hA).tsum_add (summable_mul_bdd hf hA')]
  exact tsum_congr fun e => by simp [mul_add]

theorem l2sq_nonneg (A : Field ℤ ℝ) : 0 ≤ l2sq A := tsum_nonneg fun _ => sq_nonneg _

theorem l2sq_neg (A : Field ℤ ℝ) : l2sq (-A) = l2sq A := by simp [l2sq]

theorem freeL2_sub {b : ℕ} {A A' : Field ℤ ℝ} (hA : FreeL2 b A) (hA' : FreeL2 b A') :
    FreeL2 b (A - A') :=
  ⟨Lib.Misc.memℓ2_sub hA.1 hA'.1, fun e he => by simp [hA.2 e he, hA'.2 e he]⟩

theorem freeL2_add {b : ℕ} {A A' : Field ℤ ℝ} (hA : FreeL2 b A) (hA' : FreeL2 b A') :
    FreeL2 b (A + A') :=
  ⟨Lib.Misc.memℓ2_add hA.1 hA'.1, fun e he => by simp [hA.2 e he, hA'.2 e he]⟩

section Variational

variable {p : BlockParams} {K : Kern} (hV : Fluctuation.Variational p K)
include hV

/-- `M = K + T̄*T̄` on the free fields. -/
theorem mker_pair {A : Field ℤ ℝ} (hA : FreeL2 p.b A) :
    (Mker p K).pair A A = K.pair A A + l2sq (p.Tb A) := by
  have h := hV.2.2.2.1 A 0 hA Lib.Misc.memℓ2_zero
  have hj : (K.jmap p).act (0 : Field ℤ ℝ) = 0 := Lib.SUChart.act_zero _
  rw [hj, sub_zero, Lib.Misc.pair_zero, add_zero, zero_sub, l2sq_neg] at h
  exact h.symm

/-- The identity (e.square) for the free field `A` and every `B ∈ ℓ²`. -/
theorem square_identity {A B : Field ℤ ℝ} (hA : FreeL2 p.b A) (hB : Memℓ2 B) :
    K.pair A A = K.pair (A - (K.jmap p).act B) (A - (K.jmap p).act B) +
      l2sq (p.Tb (A - (K.jmap p).act B)) + (K.prime p).pair B B - l2sq (B - p.Tb A) := by
  have h := hV.2.2.2.1 A B hA hB
  have hJ := (hV.1 B hB).1
  have h2 := mker_pair hV (freeL2_sub hA hJ)
  rw [h2] at h
  linarith

end Variational

/-! ## Finitely supported fields -/

theorem truncF_coe (s : Finset (Link ℤ)) (A : Field ℤ ℝ) : ⇑(Lib.Misc.truncF s A) = trunc s A := by
  funext e; simp [Lib.Misc.truncF, trunc, Finsupp.onFinset_apply]

theorem quad_add_grad {K : Kern} (hs : K.IsSymm) (hv : K.VanishesOnGrad) (A0 : Link ℤ →₀ ℝ)
    (φ : Pt ℤ →₀ ℝ) : K.quad (A0 + gradFin φ) = K.quad A0 := by
  classical
  set G := gradFin φ with hG
  set S := A0.support ∪ G.support with hS
  have hA0 : A0.support ⊆ S := Finset.subset_union_left
  have hGS : G.support ⊆ S := Finset.subset_union_right
  have hsum : ∀ x, ∑ y ∈ S, K x y * G y = 0 := by
    intro x
    have := hv φ x
    rw [← this]
    refine (tsum_eq_sum (s := S) fun y hy => ?_).symm
    have : G y = 0 := Finsupp.notMem_support_iff.1 fun h => hy (hGS h)
    simp [hG] at this
    simp [hG, this]
  have key : ∀ X : Link ℤ →₀ ℝ, ∑ x ∈ S, ∑ y ∈ S, X x * K x y * G y = 0 := by
    intro X
    refine Finset.sum_eq_zero fun x _ => ?_
    have : ∑ y ∈ S, X x * K x y * G y = X x * ∑ y ∈ S, K x y * G y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [this, hsum, mul_zero]
  have key' : ∀ X : Link ℤ →₀ ℝ, ∑ x ∈ S, ∑ y ∈ S, G x * K x y * X y = 0 := by
    intro X
    rw [Finset.sum_comm]
    rw [← key X]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [hs x y]; ring
  have hsupp : (A0 + G).support ⊆ S := fun x hx => by
    rcases Finset.mem_union.1 (Finsupp.support_add hx) with h | h
    · exact hA0 h
    · exact hGS h
  rw [Lib.Misc.quad_eq_sum_superset K _ S hsupp, Lib.Misc.quad_eq_sum_superset K A0 S hA0]
  have e1 : ∀ x y, (A0 + G) x * K x y * (A0 + G) y =
      A0 x * K x y * A0 y + A0 x * K x y * G y + G x * K x y * A0 y + G x * K x y * G y := by
    intro x y; simp only [Finsupp.add_apply]; ring
  simp only [e1, Finset.sum_add_distrib, key, key', add_zero]

end YMFlow.M1.Covariance
