module

public import YMFlow.M2.Proofs.Output.GaugeC
public import YMFlow.M2.Proofs.Output.Poly
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.SUChart.SUChart07
import YMFlow.Lib.Taylor.Taylor04
public import YMFlow.Lib.Taylor.Taylor23

/-!
# Finitely supported fields of `ℤ⁴` on a large torus

For finitely supported `A` and `φ` and a torus of side `L_c` larger than the support, the projections
`projFieldZ A` and `projPt φ` give a torus curve `(zB)^{zψ}` which is `(zA)^{zφ}` at the projected links of
`S = gaugeSupp A φ` and zero elsewhere (`gcurve_proj`, `gcurve_proj_zero`). A polynomial of the torus at a field
supported in the projection of `S` is a sum over `S` (`polyK_proj`); a form of `ℤ⁴` is expanded in the basis
`u_α` in the same way (`evalOn_expand`).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Output

open Finset

variable {N : ℕ}

/-- For a large torus the projection is injective on a finite set of points. -/
theorem proj_injOn (P : Finset (Pt ℤ)) :
    ∃ m : ℕ, ∀ L : ℕ+, m ≤ (L : ℕ) → Set.InjOn (proj L) (P : Set (Pt ℤ)) := by
  set R := P.sup fun x => ∑ i, (x i).natAbs
  refine ⟨2 * R + 1, fun L hL x hx y hy hxy => funext fun i => ?_⟩
  have hb : ∀ z ∈ P, |z i| ≤ R := by
    intro z hz
    have h1 : (z i).natAbs ≤ ∑ j, (z j).natAbs :=
      Finset.single_le_sum (f := fun j => (z j).natAbs) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : ∑ j, (z j).natAbs ≤ R := Finset.le_sup (f := fun x : Pt ℤ => ∑ j, (x j).natAbs) hz
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans h2
  have hdiv : ((L : ℕ) : ℤ) ∣ y i - x i :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (x i) (y i) L).1 (congr_fun hxy i)
  have hlt : |y i - x i| < ((L : ℕ) : ℤ) := by
    have := abs_sub (y i) (x i)
    have h1 := hb x hx
    have h2 := hb y hy
    have h3 : ((2 * R + 1 : ℕ) : ℤ) ≤ ((L : ℕ) : ℤ) := by exact_mod_cast hL
    push_cast at h3
    linarith
  have := Int.eq_zero_of_abs_lt_dvd hdiv hlt
  linarith

/-- The endpoints of the links of a finite set. -/
@[expose] def linkPts (S : Finset (Link ℤ)) : Finset (Pt ℤ) := S.image Prod.fst ∪ S.image Link.tgt

theorem projLink_injOn {L : ℕ+} {S : Finset (Link ℤ)}
    (h : Set.InjOn (proj L) (linkPts S : Set (Pt ℤ))) : Set.InjOn (projLink L) (S : Set (Link ℤ)) := by
  intro e he e' he' hee
  have h1 : proj L e.1 = proj L e'.1 := congr_arg Prod.fst hee
  have h2 : (projLink L e).2 = (projLink L e').2 := congr_arg Prod.snd hee
  have := h (by simp [linkPts] at he ⊢; exact Or.inl ⟨e.2, he⟩)
    (by simp [linkPts] at he' ⊢; exact Or.inl ⟨e'.2, he'⟩) h1
  exact Prod.ext this h2

/-- The projection of a finitely supported function of the points. -/
@[expose] def projPt (L : ℕ+) (φ : Pt ℤ →₀ Lie N) : Pt (Torus L) → Lie N := fun x' =>
  ∑ x ∈ φ.support.filter (fun x => proj L x = x'), φ x

theorem projPt_proj {L : ℕ+} (φ : Pt ℤ →₀ Lie N) {P : Set (Pt ℤ)} (hinj : Set.InjOn (proj L) P)
    (hP : (φ.support : Set (Pt ℤ)) ⊆ P) {x : Pt ℤ} (hx : x ∈ P) : projPt L φ (proj L x) = φ x := by
  unfold projPt
  rw [Finset.sum_eq_single x]
  · intro b hb hbx
    rw [Finset.mem_filter] at hb
    exact absurd (hinj (hP hb.1) hx hb.2) hbx
  · intro hx'
    rw [Finset.mem_filter, not_and_or] at hx'
    rcases hx' with h | h
    · exact Finsupp.notMem_support_iff.1 h
    · exact absurd rfl h

theorem projPt_eq_zero {L : ℕ+} (φ : Pt ℤ →₀ Lie N) {x' : Pt (Torus L)}
    (h : ∀ x ∈ φ.support, proj L x ≠ x') : projPt L φ x' = 0 := by
  unfold projPt
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_filter] at hx
  exact absurd hx.2 (h x hx.1)

theorem projFieldZ_projLink {L : ℕ+} (A : Link ℤ →₀ Lie N) {S : Set (Link ℤ)}
    (hinj : Set.InjOn (projLink L) S) (hS : (A.support : Set (Link ℤ)) ⊆ S) {e : Link ℤ} (he : e ∈ S) :
    projFieldZ L A (projLink L e) = A e := by
  unfold projFieldZ
  rw [Finset.sum_eq_single e]
  · intro b hb hbe
    rw [Finset.mem_filter] at hb
    exact absurd (hinj (hS hb.1) he hb.2) hbe
  · intro he'
    rw [Finset.mem_filter, not_and_or] at he'
    rcases he' with h | h
    · exact Finsupp.notMem_support_iff.1 h
    · exact absurd rfl h

theorem projFieldZ_eq_zero {L : ℕ+} (A : Link ℤ →₀ Lie N) {f : Link (Torus L)}
    (h : ∀ e ∈ A.support, projLink L e ≠ f) : projFieldZ L A f = 0 := by
  unfold projFieldZ
  refine Finset.sum_eq_zero fun e he => ?_
  rw [Finset.mem_filter] at he
  exact absurd he.2 (h e he.1)

theorem mem_gaugeSupp_left {A : Link ℤ →₀ Lie N} {φ : Pt ℤ →₀ Lie N} {e : Link ℤ} (he : e ∈ A.support) :
    e ∈ gaugeSupp A φ := Finset.mem_union_left _ he

theorem mem_gaugeSupp_pt {A : Link ℤ →₀ Lie N} {φ : Pt ℤ →₀ Lie N} {x : Pt ℤ} (hx : x ∈ φ.support)
    (i : Dir) : (x, i) ∈ gaugeSupp A φ ∧ (x - unit i, i) ∈ gaugeSupp A φ := by
  constructor <;>
  · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩⟩)
    simp

/-- The points used by the projected curve. -/
@[expose] def curvePts (A : Link ℤ →₀ Lie N) (φ : Pt ℤ →₀ Lie N) : Finset (Pt ℤ) :=
  linkPts (gaugeSupp A φ) ∪ φ.support

theorem gcurve_proj {L : ℕ+} (A : Link ℤ →₀ Lie N) (φ : Pt ℤ →₀ Lie N)
    (hinj : Set.InjOn (proj L) (curvePts A φ : Set (Pt ℤ))) {e : Link ℤ} (he : e ∈ gaugeSupp A φ) (z : ℝ) :
    gcurve (projFieldZ L A) (projPt L φ) z (projLink L e) = gaugeLie (z • ⇑A) (z • ⇑φ) e := by
  have hinjL : Set.InjOn (projLink L) (gaugeSupp A φ : Set (Link ℤ)) :=
    projLink_injOn (hinj.mono (by intro x hx; simp only [curvePts, Finset.coe_union]; exact Or.inl hx))
  have hφ : (φ.support : Set (Pt ℤ)) ⊆ curvePts A φ := by
    intro x hx; simp only [curvePts, Finset.coe_union]; exact Or.inr hx
  have h1 : e.1 ∈ (curvePts A φ : Set (Pt ℤ)) := by
    simp only [curvePts, linkPts, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
      Finset.mem_coe]
    exact Or.inl (Or.inl ⟨e, he, rfl⟩)
  have h2 : e.tgt ∈ (curvePts A φ : Set (Pt ℤ)) := by
    simp only [curvePts, linkPts, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
      Finset.mem_coe]
    exact Or.inl (Or.inr ⟨e, he, rfl⟩)
  rw [Lib.Taylor.gaugeLie_smul_apply]
  simp only [gcurve]
  rw [Lib.Misc.projLink_tgt, projPt_proj φ hinj hφ h2, projFieldZ_projLink A hinjL
    (fun x hx => mem_gaugeSupp_left hx) he]
  rw [show (projLink L e).1 = proj L e.1 from rfl, projPt_proj φ hinj hφ h1]

theorem gcurve_proj_zero {L : ℕ+} (A : Link ℤ →₀ Lie N) (φ : Pt ℤ →₀ Lie N) {f : Link (Torus L)}
    (hf : f ∉ (gaugeSupp A φ).image (projLink L)) (z : ℝ) :
    gcurve (projFieldZ L A) (projPt L φ) z f = 0 := by
  have hB : projFieldZ L A f = 0 := projFieldZ_eq_zero A fun e he hef =>
    hf (Finset.mem_image.2 ⟨e, mem_gaugeSupp_left he, hef⟩)
  have h1 : projPt L φ f.1 = 0 := projPt_eq_zero φ fun x hx hxf =>
    hf (Finset.mem_image.2 ⟨(x, f.2), (mem_gaugeSupp_pt hx f.2).1, Prod.ext hxf rfl⟩)
  have h2 : projPt L φ f.tgt = 0 := projPt_eq_zero φ fun x hx hxf =>
    hf (Finset.mem_image.2 ⟨(x - unit f.2, f.2), (mem_gaugeSupp_pt hx f.2).2, by
      refine Prod.ext ?_ rfl
      change proj L (x - unit f.2) = f.1
      rw [Lib.Misc.proj_sub, Lib.Misc.proj_unit, hxf, Link.tgt, add_sub_cancel_right]⟩)
  simp only [gcurve]
  rw [hB, h1, h2]
  simp [Lib.Taylor.gV, Lib.SUChart.expSU_zero', Lib.SUChart.logSU_one]

/-- A polynomial of the torus at a field supported in the projection of `S`, as a sum over `S`. -/
theorem polyK_proj {L : ℕ+} {d : ℕ} (F : CKern (Link (Torus L)) N d) (S : Finset (Link ℤ))
    (hinj : Set.InjOn (projLink L) (S : Set (Link ℤ))) (y : Field (Torus L) (Lie N)) (Y : Field ℤ (Lie N))
    (hy : ∀ e ∈ S, y (projLink L e) = Y e) (hy0 : ∀ f, f ∉ S.image (projLink L) → y f = 0) :
    Lib.Taylor.formE F y = ∑ es ∈ Fintype.piFinset (fun _ : Fin d => S), ∑ α : Fin d → LieIdx N,
      F (fun i => (projLink L (es i), α i)) * ∏ i, inner ℝ (lieBasis N (α i)) (Y (es i)) := by
  unfold Lib.Taylor.formE
  rw [← Finset.sum_subset (Finset.subset_univ (Fintype.piFinset fun _ : Fin d => S.image (projLink L)))]
  · rw [Fintype.piFinset_image (fun _ => projLink L) (fun _ => S), Finset.sum_image]
    · refine Finset.sum_congr rfl fun es hes => Finset.sum_congr rfl fun α _ => ?_
      rw [Fintype.mem_piFinset] at hes
      congr 1
      exact Finset.prod_congr rfl fun i _ => by rw [hy _ (hes i)]
    · intro es hes es' hes' h
      funext i
      exact hinj (Fintype.mem_piFinset.1 hes i) (Fintype.mem_piFinset.1 hes' i) (congr_fun h i)
  · intro c _ hc
    rw [Fintype.mem_piFinset] at hc
    push Not at hc
    obtain ⟨i, hi⟩ := hc
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp
    · rw [hy0 _ hi, inner_zero_right]

/-- A form of `ℤ⁴` in the basis `u_α`. -/
theorem evalOn_expand {l : ℕ} (F : Form N l) (S : Finset (Link ℤ)) (Y : Field ℤ (Lie N)) :
    F.evalOn S Y = ∑ es ∈ Fintype.piFinset (fun _ : Fin l => S), ∑ α : Fin l → LieIdx N,
      F es (fun i => lieBasis N (α i)) * ∏ i, inner ℝ (lieBasis N (α i)) (Y (es i)) := by
  unfold Form.evalOn
  refine Finset.sum_congr rfl fun es _ => ?_
  have e : (fun i => Y (es i)) = fun i => ∑ a, inner ℝ (lieBasis N a) (Y (es i)) • lieBasis N a :=
    funext fun i => ((lieBasis N).sum_repr' _).symm
  rw [e, ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]

end YMFlow.M2.Proofs.Output
