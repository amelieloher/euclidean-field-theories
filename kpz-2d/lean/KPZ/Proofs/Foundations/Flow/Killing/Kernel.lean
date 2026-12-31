module

public import KPZ.Statements.Foundations.Killing
import KPZ.Proofs.Foundations.FeynmanKac.Laws
import KPZ.Proofs.Foundations.FeynmanKac.Measurability
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Foundations.Flow.Killing.Cell
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Fin
import KPZ.Proofs.Common.Lattice

/-!
# Periodic kernels for the attracted transfer

The Gaussian upper bound and lattice invariance for the kernel of (5.1),
at Section 5.1.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations.Killing

variable {l : ℝ≥0∞} {n : ℕ}

public theorem torusHeat_pos (hl : 0 < l.toReal) {t : ℝ} (ht : 0 < t)
    (X : Fin n → Plane) : 0 < torusHeat l t X :=
  Finset.prod_pos fun i _ => freeHeat_periodized_pos hl.ne' ht (X i)

public theorem measurable_torusHeat (l : ℝ≥0∞) (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → Plane) => torusHeat l p.1 p.2) :=
  by
    let _ : Countable (lattice l) := KPZ.countable_lattice l
    refine Finset.measurable_prod _ fun i _ => Measurable.tsum fun β => ?_
    let F (p : ℝ × (Fin n → Plane)) := (p.1, p.2 i - (β : Plane))
    have hF : Measurable F :=
      measurable_fst.prodMk (((measurable_pi_apply i).comp measurable_snd).sub_const _)
    exact resolvent_measurable_heatKernel.comp hF

private theorem sum_pairs (n : ℕ) :
    (∑ i : Fin n, ((Finset.Ioi i).card : ℝ)) = n * (n - 1) / 2 := by
  have h : (∑ i : Fin n, (Finset.Ioi i).card) * 2 = n * (n - 1) := by
    have hc (i : Fin n) : (Finset.Ioi i).card = (i.rev : ℕ) := by
      rw [Fin.card_Ioi, Fin.val_rev]
      omega
    simp_rw [hc]
    change (∑ i, ((Fin.revPerm i : Fin n) : ℕ)) * 2 = _
    rw [Equiv.sum_comp Fin.revPerm (fun i : Fin n => (i : ℕ)), ← Finset.sum_range (f := fun i : ℕ => i)]
    exact Finset.sum_range_id_mul_two n
  cases n with
  | zero => simp
  | succ n =>
    push_cast at h ⊢
    have hh := congrArg (fun k : ℕ => (k : ℝ)) h
    push_cast at hh
    linarith

public theorem potential_bounds (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) (hdl : ENNReal.ofReal d ≤ l) (X : Fin n → Plane) :
    0 ≤ pairSumPotential η d v l X ∧
      pairSumPotential η d v l X ≤ n * (n - 1) / 2 * pairPotential η d v 0 := by
  have hb (i j : Fin n) :=
    moments_periodized_pairPotential_bounds η hd hv hl hdl (X i - X j)
  unfold pairSumPotential
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hb i j).1, ?_⟩
  rw [← sum_pairs, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j _ => (hb i j).2

public theorem attractedKernel_gaussian (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) (hlt : l < ⊤) (hdl : ENNReal.ofReal d ≤ l) {t : ℝ} (ht : 0 < t)
    (Z X : Fin n → Plane) :
    attractedKernel η d v l t Z X ≤
      ENNReal.ofReal (Real.exp (n * (n - 1) / 2 * pairPotential η d v 0 * t) *
        torusHeat l t (X - Z)) := by
  let V := pairSumPotential η d v l (n := n)
  let K : ℝ := n * (n - 1) / 2 * pairPotential η d v 0
  have hV := (moments_continuous_pairSumPotential (v := v) η hd hl n).measurable
  have hbd (Y : Fin n → Plane) : |V Y| ≤ K := by
    obtain ⟨hp, hb⟩ := potential_bounds η hd hv hl hdl Y
    rwa [abs_of_nonneg hp]
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, torusHeat_sum_lifts
    (ENNReal.toReal_pos hl.ne' hlt.ne) ht, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro β
  have h := (feynmanKacKernelLaws n V hV K hbd 0 t t ht ht Z
    (fun i => X i + (β i : Plane))).1
  simpa only [V, K, Pi.zero_apply, Pi.sub_apply, smul_zero, sub_zero, add_sub_right_comm] using h

public theorem measurable_attractedKernel (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hl : 0 < l)
    (n : ℕ) :
    Measurable (fun p : ℝ × ((Fin n → Plane) × (Fin n → Plane)) =>
      attractedKernel η d v l p.1 p.2.1 p.2.2) := by
  let E := Fin n → Plane
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  let V : E → ℝ := pairSumPotential η d v l
  let k (p : (ℝ × E) × (E × E)) := feynmanKacKernel V p.1.2 p.1.1 p.2.1 p.2.2
  have hk : Measurable k := feynmanKacMeasurability n V
    (moments_continuous_pairSumPotential (v := v) η hd hl n).measurable
  let F (β : Fin n → lattice l) (p : ℝ × (E × E)) :=
    ((p.1, (0 : E)), (p.2.1, p.2.2 + fun i => (β i : Plane)))
  have hF (β : Fin n → lattice l) : Measurable (F β) :=
    (measurable_fst.prodMk measurable_const).prodMk
      (measurable_snd.fst.prodMk (measurable_snd.snd.add_const _))
  have hm (β : Fin n → lattice l) : Measurable (fun p => k (F β p)) := hk.comp (hF β)
  change Measurable (fun p => ∑' β, k (F β p))
  exact Measurable.tsum hm

private def addLift (β : Fin n → lattice l) : (Fin n → lattice l) ≃ (Fin n → lattice l) where
  toFun γ i := ⟨(γ i : Plane) + β i, KPZ.add_mem_lattice (γ i).2 (β i).2⟩
  invFun γ i := ⟨(γ i : Plane) + -(β i : Plane),
    KPZ.add_mem_lattice (γ i).2 (WeightAux.neg_mem_lattice (β i).2)⟩
  left_inv γ := funext fun i => Subtype.ext (by change _ + _ + -_ = _; abel)
  right_inv γ := funext fun i => Subtype.ext (by change _ + -_ + _ = _; abel)

public theorem torusHeat_lattice (t : ℝ) (X β : Fin n → Plane)
    (hb : ∀ i, β i ∈ lattice l) : torusHeat l t (X + β) = torusHeat l t X := by
  unfold torusHeat
  exact Finset.prod_congr rfl fun i _ => WeightAux.periodize_add_lattice l _ _ (hb i)

public theorem pairSum_lattice (η : Mollifier) (d v : ℝ) (X β : Fin n → Plane)
    (hb : ∀ i, β i ∈ lattice l) :
    pairSumPotential η d v l (X + β) = pairSumPotential η d v l X := by
  unfold pairSumPotential
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show (X + β) i - (X + β) j = (X i - X j) + (β i + -β j) by
    simp only [Pi.add_apply]; abel]
  exact WeightAux.periodize_add_lattice l _ _
    (KPZ.add_mem_lattice (hb i) (WeightAux.neg_mem_lattice (hb j)))

public theorem kernel_shift (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hl : 0 < l)
    (t : ℝ) (X Y β : Fin n → Plane) (hb : ∀ i, β i ∈ lattice l) :
    feynmanKacKernel (pairSumPotential η d v l) 0 t (X + β) (Y + β) =
      feynmanKacKernel (pairSumPotential η d v l) 0 t X Y := by
  have hV := (moments_continuous_pairSumPotential (v := v) η hd hl n).measurable
  simp only [FeynmanKac.feynmanKacKernel_eq hV]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => by simp only [Pi.add_apply, add_sub_add_right_eq_sub]
  · apply lintegral_congr
    intro b
    congr 2
    apply intervalIntegral.integral_congr
    intro r _
    have he : (fun i => bridgePath 0 t ((X + β) i) ((Y + β) i) (b i) r) =
        (fun i => bridgePath 0 t (X i) (Y i) (b i) r) + β := by
      funext i
      simp only [Pi.add_apply, bridgePath, ContinuousMap.coe_mk, add_sub_add_right_eq_sub]
      abel
    dsimp only
    rw [he, pairSum_lattice η d v _ β hb]

public theorem attractedKernel_lattice_right (η : Mollifier) (d v t : ℝ)
    (X Y β : Fin n → Plane) (hb : ∀ i, β i ∈ lattice l) :
    attractedKernel η d v l t X (Y + β) = attractedKernel η d v l t X Y := by
  unfold attractedKernel
  rw [← (addLift (fun i => ⟨β i, hb i⟩)).tsum_eq
    (fun γ => feynmanKacKernel (pairSumPotential η d v l) 0 t X (fun i => Y i + (γ i : Plane)))]
  exact tsum_congr fun γ => congrArg (feynmanKacKernel (pairSumPotential η d v l) 0 t X)
    (funext fun i => by simp only [Pi.add_apply, addLift, Equiv.coe_fn_mk]; abel)

public theorem attractedKernel_lattice_left (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hl : 0 < l)
    (t : ℝ) (X Y β : Fin n → Plane) (hb : ∀ i, β i ∈ lattice l) :
    attractedKernel η d v l t (X + β) Y = attractedKernel η d v l t X Y := by
  rw [← attractedKernel_lattice_right η d v t (X + β) Y β hb]
  unfold attractedKernel
  refine tsum_congr fun γ => ?_
  rw [← kernel_shift η hd hl t X (fun i => Y i + (γ i : Plane)) β hb]
  congr 1
  funext i
  simp only [Pi.add_apply]
  abel

end KPZ.Foundations.Killing
