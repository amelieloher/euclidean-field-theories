module

public import YMFlow.M1.Proofs.Fluctuation.TorG
import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Misc.Misc13

/-!
# Algebra of periodic kernels: products, transposes, sums (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

variable {L L₁ L₂ L₃ : ℕ+}

/-- The fibre sum `Σ_{f' above w} X(g, f')` at an arbitrary first argument. -/
def gK (L : ℕ+) (X : Link ℤ → Link ℤ → ℝ) (g : Link ℤ) (w : Link (Torus L)) : ℝ :=
  ∑' f' : (projLink L ⁻¹' {w}), X g f'

theorem gK_act (X : Link ℤ → Link ℤ → ℝ) (g : Link ℤ) (A : Link (Torus L) → ℝ)
    (hs : Summable fun f' : Link ℤ => X g f' * periodic L A f') :
    ∑ u, gK L X g u * A u = ∑' f', X g f' * periodic L A f' := by
  have h := hs.hasSum.tsum_fiberwise (projLink L)
  rw [← (hasSum_fintype _).unique h]
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold gK
  rw [← tsum_mul_right]
  refine tsum_congr fun b => ?_
  have hb : projLink L b.1 = f := b.2
  simp [periodic, hb]

/-- The indicator of the fibre above `w`. -/
def chi (L : ℕ+) (w : Link (Torus L)) : Link ℤ → ℝ := periodic L (Pi.single w 1)

theorem chi_abs (w : Link (Torus L)) (f : Link ℤ) : |chi L w f| ≤ 1 := by
  unfold chi periodic
  rw [Pi.single_apply]
  split_ifs <;> simp

theorem rowB_nonneg {X : Link ℤ → Link ℤ → ℝ} {S : ℝ} (hX : Lib.Misc.RowB X S) : 0 ≤ S :=
  le_trans (tsum_nonneg fun _ => abs_nonneg _) (hX ((0 : Pt ℤ), (0 : Dir))).2

theorem gK_eq_kact {X : Link ℤ → Link ℤ → ℝ} {S : ℝ} (hX : Lib.Misc.RowB X S) (g : Link ℤ)
    (w : Link (Torus L)) : gK L X g w = Lib.Misc.kact X (chi L w) g := by
  unfold Lib.Misc.kact chi
  rw [← gK_act X g _ ?_]
  · rw [Finset.sum_eq_single w]
    · simp
    · intro u _ hu; simp [hu]
    · simp
  · refine (hX g).1.of_norm_bounded fun f => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (chi_abs w f)

theorem perKern_eq_kact {X : Link ℤ → Link ℤ → ℝ} {S : ℝ} (hX : Lib.Misc.RowB X S) (e : Link (Torus L₁))
    (w : Link (Torus L₂)) : perKern L₁ L₂ X e w = Lib.Misc.kact X (chi L₂ w) (liftLink e) :=
  gK_eq_kact hX (liftLink e) w

theorem gK_eq_tsum (X : Link ℤ → Link ℤ → ℝ) (g : Link ℤ) (w : Link (Torus L)) :
    gK L X g w = ∑' v : Pt ℤ, X g (liftPt w.1 + (L : ℤ) • v, w.2) := by
  unfold gK
  rw [← (fibreEquiv L w).tsum_eq]
  rfl

theorem gK_per {X : Link ℤ → Link ℤ → ℝ} (hX : PerInv L₁ L₂ X) (g : Link ℤ) (w : Link (Torus L₂)) :
    gK L₂ X g w = perKern L₁ L₂ X (projLink L₁ g) w := by
  have h := perKern_proj hX g (liftLink w)
  rw [projLink_liftLink] at h
  rw [h, gK_eq_tsum]
  rfl

/-- The product of periodic kernels is the periodic kernel of the product. -/
theorem perKern_mul {X Y : Link ℤ → Link ℤ → ℝ} {S S' : ℝ} (hX : Lib.Misc.RowB X S) (hY : Lib.Misc.RowB Y S')
    (hYp : PerInv L₂ L₃ Y) (e : Link (Torus L₁)) (w : Link (Torus L₃)) :
    ∑ u, perKern L₁ L₂ X e u * perKern L₂ L₃ Y u w = perKern L₁ L₃ (kmul X Y) e w := by
  rw [perKern_eq_kact ((YMFlow.M1.Fluctuation.RowB.mul hX) hY (rowB_nonneg hY)) e w,
    ← kact_comp hX hY zero_le_one (chi_abs w) (liftLink e)]
  have hz : Lib.Misc.kact Y (chi L₃ w) = periodic L₂ (fun u => perKern L₂ L₃ Y u w) := funext fun g => by
    rw [← gK_eq_kact hY, gK_per hYp]; rfl
  rw [hz]
  refine perKern_act L₁ L₂ X e _ (((hX (liftLink e)).1.mul_right
    (∑ t, |perKern L₂ L₃ Y t w|)).of_norm_bounded fun g => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (periodic_bound _ g) (abs_nonneg _)

theorem perInv_ktr {X : Link ℤ → Link ℤ → ℝ} (hX : PerInv L₁ L₂ X) : PerInv L₂ L₁ (Lib.Misc.ktr X) :=
  fun q e f => hX q f e

/-- The periodic kernel of the transpose. -/
theorem perKern_ktr {X : Link ℤ → Link ℤ → ℝ} (hX : PerInv L₁ L₂ X) (e : Link (Torus L₂))
    (f : Link (Torus L₁)) : perKern L₂ L₁ (Lib.Misc.ktr X) e f = perKern L₁ L₂ X f e := by
  rw [perKern_eq_tsum_translates, perKern_eq_tsum_translates, ← (Equiv.neg (Pt ℤ)).tsum_eq]
  refine tsum_congr fun v => ?_
  have h := hX v (liftPt f.1 + (L₁ : ℤ) • -v, f.2) (liftPt e.1, e.2)
  simp only [smul_neg, neg_add_cancel_right] at h
  simp only [Lib.Misc.ktr, liftLink, Equiv.neg_apply, smul_neg]
  rw [← h]

theorem summable_fibre {X : Link ℤ → Link ℤ → ℝ} {S : ℝ} (hX : Lib.Misc.RowB X S) (g : Link ℤ)
    (w : Link (Torus L)) : Summable fun f' : (projLink L ⁻¹' {w}) => X g f' :=
  (hX g).1.of_abs.subtype _

theorem perKern_add {X Y : Link ℤ → Link ℤ → ℝ} {S S' : ℝ} (hX : Lib.Misc.RowB X S) (hY : Lib.Misc.RowB Y S')
    (e : Link (Torus L₁)) (w : Link (Torus L₂)) :
    perKern L₁ L₂ (X + Y) e w = perKern L₁ L₂ X e w + perKern L₁ L₂ Y e w := by
  unfold perKern
  rw [← Summable.tsum_add (summable_fibre hX _ w) (summable_fibre hY _ w)]
  rfl

theorem perKern_sub {X Y : Link ℤ → Link ℤ → ℝ} {S S' : ℝ} (hX : Lib.Misc.RowB X S) (hY : Lib.Misc.RowB Y S')
    (e : Link (Torus L₁)) (w : Link (Torus L₂)) :
    perKern L₁ L₂ (X - Y) e w = perKern L₁ L₂ X e w - perKern L₁ L₂ Y e w := by
  unfold perKern
  rw [← Summable.tsum_sub (summable_fibre hX _ w) (summable_fibre hY _ w)]
  rfl

theorem perKern_idK (e w : Link (Torus L)) :
    perKern L L Kern.idK e w = if e = w then 1 else 0 := by
  rw [perKern_eq_kact rowB_idK]
  show Lib.Misc.kact (fun i j : Link ℤ => if i = j then (1 : ℝ) else 0) _ _ = _
  rw [kact_delta]
  simp only [chi, periodic, projLink_liftLink, Pi.single_apply]

/-- The tree is periodic on a torus whose side is a multiple of `b`. -/
theorem inTreeT_proj {b : ℕ} (h : b ∣ (L : ℕ)) (x : Link ℤ) :
    inTreeT b (projLink L x) ↔ inTree b x := by
  obtain ⟨m, hm⟩ := h
  have e1 : (L : ℤ) • -Lib.Misc.qof L x.1 = coarseZ b ((m : ℤ) • -Lib.Misc.qof L x.1) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, coarseZ, hm]
    push_cast; ring
  show inTree b (liftPt (proj L x.1), x.2) ↔ _
  rw [lift_proj_eq, e1, Lib.Graphs.inTree_shift]

end YMFlow.M1.Fluctuation
