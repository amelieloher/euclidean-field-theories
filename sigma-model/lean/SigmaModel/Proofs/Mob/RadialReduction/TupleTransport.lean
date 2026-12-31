module

public import SigmaModel.Proofs.Mob.RadialReduction.Reorder
public import SigmaModel.Proofs.Mob.RadialReduction.ShrinkTelescope

/-! L5192–L5240. The uniform tuple transport through merging and shrinking. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped ENNReal NNReal

/-- Once the analytic group and single-test replacements are available on each level,
a whole tuple is predicted to one final square. The choices are independent of the
period, and its original tensor coordinates are retained. -/
theorem tuple_transport {P : Type*} {Ω : P → Type} [∀ t, MeasurableSpace (Ω t)]
    {n d : ℕ} (hd : 0 < d) {B : ℝ} (hB : 0 ≤ B)
    (μ : ∀ t, Measure (Ω t)) (p : ℝ≥0) (hp : 1 ≤ p)
    (o : ℕ → Fin d → Lattice) (r : ℕ → ℕ) (f : ∀ t, ℕ → Ω t → Lattice → Amb n)
    (V : P → Finset Lattice) (z : ℕ → Lattice → Lattice) (m c : ℕ)
    (e : ℕ → ℝ) (he : ∀ i < m+c, 0 ≤ e i)
    (F : ∀ j : Fin d, LocalTest (spinWindow (o 0 j) (r 0)) n 1 1 B)
    (hgroup : ∀ i < m, ∀ A : GroupState (Finset.univ : Finset (Fin d)) (o i) (r i) n B,
      ∃ A' : GroupState (Finset.univ : Finset (Fin d)) (o (i+1)) (r (i+1)) n B,
        ∀ t J, SpinLpLe (μ t) p
          (fun q => ((V t).card:ℝ)⁻¹ * ∑ x ∈ V t,
            (groupProduct A (fun y => f t i q (z i x+y)) J -
              groupProduct A' (fun y => f t (i+1) q (z (i+1) x+y)) J)) (e i))
    (o' : ℕ → Lattice) (r' : ℕ → ℕ)
    (hcentre : ∀ j, o m j = o' 0) (hrad : r' 0 = 24^d * r m)
    (hsingle : ∀ i < c, ∀ A : LocalTest (spinWindow (o' i) (r' i)) n d 1 ((d:ℝ)*B),
      ∃ A' : LocalTest (spinWindow (o' (i+1)) (r' (i+1))) n d 1 ((d:ℝ)*B),
        ∀ t J, SpinLpLe (μ t) p
          (fun q => ((V t).card:ℝ)⁻¹ * ∑ x ∈ V t,
            (A.test (fun y => f t (m+i) q (z (m+i) x+y.1)) J -
              A'.test (fun y => f t (m+(i+1)) q (z (m+(i+1)) x+y.1)) J)) (e (m+i))) :
    ∃ G : LocalTest (spinWindow (o' c) (r' c)) n d 1 ((d:ℝ)*B),
      ∀ t (J : Fin d → Fin n), SpinLpLe (μ t) p
        (fun q => ((V t).card:ℝ)⁻¹ * ∑ x ∈ V t,
          ((∏ j : Fin d, (F j).test (fun y => f t 0 q (z 0 x+y.1)) (fun _ => J j)) -
            G.test (fun y => f t (m+c) q (z (m+c) x+y.1)) J))
        ((∑ i ∈ Finset.range m, e i)+(∑ i ∈ Finset.range c, e (m+i))) := by
  classical
  obtain ⟨A,hA⟩ := start_state (s := (Finset.univ : Finset (Fin d))) hB F
  obtain ⟨A',hA'⟩ := group_telescope μ p hp (Finset.univ : Finset (Fin d)) o r f V z m e
    (fun i hi => he i (by omega)) hgroup A
  obtain ⟨G,hG⟩ := finish_group_state hd A' (o' 0) hcentre
  have hrad' : spinWindow (o' 0) (24^d*r m) = spinWindow (o' 0) (r' 0) := by rw [hrad]
  obtain ⟨G₀,hG₀⟩ := change_local_window hrad' rfl G
  obtain ⟨G',hG'⟩ := shrink_telescope μ p hp o' r' (fun t i => f t (m+i)) V
    (fun i => z (m+i)) c (fun i => e (m+i)) (fun i hi => he (m+i) (by omega)) hsingle G₀
  refine ⟨G',fun t J => ?_⟩
  have h₁ := hA' t J
  have h₂ := hG' t J
  let u := fun q : Ω t => ((V t).card:ℝ)⁻¹ * ∑ x ∈ V t,
    ∏ j : Fin d, (F j).test (fun y => f t 0 q (z 0 x+y.1)) (fun _ => J j)
  let v := fun q : Ω t => ((V t).card:ℝ)⁻¹ * ∑ x ∈ V t,
    G₀.test (fun y => f t m q (z m x+y.1)) J
  let w := fun q : Ω t => ((V t).card:ℝ)⁻¹ * ∑ x ∈ V t,
    G'.test (fun y => f t (m+c) q (z (m+c) x+y.1)) J
  have h₁' : SpinLpLe (μ t) p (u-v) (∑ i ∈ Finset.range m, e i) := by
    convert h₁ using 1
    funext q
    simp only [u,v,Pi.sub_apply,← mul_sub,← Finset.sum_sub_distrib,hA,hG]
    apply congrArg (fun s : ℝ => ((V t).card:ℝ)⁻¹ * s)
    apply Finset.sum_congr rfl
    intro x hx
    rw [hG₀ (fun y => f t m q (z m x+y))]
  have h₂' : SpinLpLe (μ t) p (v-w) (∑ i ∈ Finset.range c, e (m+i)) := by
    convert h₂ using 1
    funext q
    simp only [v,w,Pi.sub_apply,← mul_sub,← Finset.sum_sub_distrib,Nat.add_zero]
  have hC₁ : 0 ≤ ∑ i ∈ Finset.range m, e i :=
    Finset.sum_nonneg fun i hi => he i (by have := Finset.mem_range.mp hi; omega)
  have hC₂ : 0 ≤ ∑ i ∈ Finset.range c, e (m+i) :=
    Finset.sum_nonneg fun i hi => he (m+i) (by have := Finset.mem_range.mp hi; omega)
  have h₃ := SpinPredictionBounds.lp_sub_triangle hp hC₁ hC₂ h₁' h₂'
  rw [show u-v+(v-w) = u-w by abel] at h₃
  convert h₃ using 1
  funext q
  simp only [u,w,Pi.sub_apply,← mul_sub,← Finset.sum_sub_distrib]

end SigmaModel.MobRadialReduction

