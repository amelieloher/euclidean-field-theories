module

public import SigmaModel.Statements.Del.ReverseBias
public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Statements.Hist.Kernels
import SigmaModel.Proofs.Compact.LocalCentres.Pullback
import SigmaModel.Proofs.Compact.LocalCentres.Decay
import Mathlib.Probability.Kernel.WithDensity

/-!
# Assembly of p.del.reverse
Tools for the assembly of p.del.reverse: balls on the torus, histories which avoid a set,
and an extension of a measurable family of probability measures to a Markov kernel.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.DelPairedReverse

section Geometry
variable {R : ℕ} [NeZero R]

theorem nbhd_nbhd (A : Finset (Site R R)) (r s : ℕ) :
    Compact.neighbourhood (Compact.neighbourhood A r) s ⊆ Compact.neighbourhood A (r+s) := by
  intro x hx
  simp only [Compact.neighbourhood,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
  obtain ⟨y,⟨z,hz,hyz⟩,hxy⟩ := hx
  exact ⟨z,hz,(CompactLocalCentres.siteDist_triangle x y z).trans (by omega)⟩

theorem nbhd_mono (A : Finset (Site R R)) {r s : ℕ} (h : r ≤ s) :
    Compact.neighbourhood A r ⊆ Compact.neighbourhood A s := by
  intro x hx
  simp only [Compact.neighbourhood,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
  obtain ⟨y,hy,hxy⟩ := hx
  exact ⟨y,hy,hxy.trans h⟩

theorem self_nbhd (A : Finset (Site R R)) (r : ℕ) : A ⊆ Compact.neighbourhood A r := by
  intro x hx
  simp only [Compact.neighbourhood,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨x,hx,by simp [siteDist]⟩

omit [NeZero R] in
theorem ball_coord {x y : ZMod R} {o : ZMod R} {r s : ℕ}
    (hy : ∃ i < 2*r+1, y = o-r+i) (h : (x-y).valMinAbs.natAbs ≤ s) :
    ∃ i < 2*(r+s)+1, x = o-((r+s : ℕ) : ZMod R)+i := by
  obtain ⟨i,hi,rfl⟩ := hy
  have hz : ((x-(o-r+i)).valMinAbs : ZMod R) = x-(o-r+i) := ZMod.coe_valMinAbs _
  generalize (x-(o-r+i)).valMinAbs = z at h hz
  have h1 : 0 ≤ (i:ℤ)+s+z := by omega
  refine ⟨((i:ℤ)+s+z).toNat,by omega,?_⟩
  have h2 : ((((i:ℤ)+s+z).toNat : ℕ) : ZMod R) = (((i:ℤ)+s+z : ℤ) : ZMod R) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg h1]
  rw [h2]
  push_cast
  rw [hz]
  ring

omit [NeZero R] in
theorem mem_ball_iff {o x : Site R R} {r : ℕ} : x ∈ Compact.ball o r ↔
    (∃ i < 2*r+1, x.1 = o.1-r+i) ∧ ∃ i < 2*r+1, x.2 = o.2-r+i := by
  simp only [Compact.ball,square,Finset.mem_image,Finset.mem_product,Finset.mem_range,
    Prod.exists]
  constructor
  · rintro ⟨i,j,⟨hi,hj⟩,rfl⟩
    exact ⟨⟨i,hi,rfl⟩,j,hj,rfl⟩
  · rintro ⟨⟨i,hi,h1⟩,j,hj,h2⟩
    exact ⟨i,j,⟨hi,hj⟩,Prod.ext h1.symm h2.symm⟩

theorem nbhd_ball {A : Finset (Site R R)} {o : Site R R} {r s : ℕ} (h : A ⊆ Compact.ball o r) :
    Compact.neighbourhood A s ⊆ Compact.ball o (r+s) := by
  intro x hx
  simp only [Compact.neighbourhood,Finset.mem_filter,Finset.mem_univ,true_and] at hx
  obtain ⟨y,hy,hxy⟩ := hx
  have hy := mem_ball_iff.1 (h hy)
  rw [mem_ball_iff]
  unfold siteDist at hxy
  exact ⟨ball_coord hy.1 (by omega),ball_coord hy.2 (by omega)⟩

theorem ball_mono {o : Site R R} {r s : ℕ} (h : r ≤ s) :
    Compact.ball o r ⊆ Compact.ball o s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (self_nbhd _ k).trans (nbhd_ball subset_rfl)

omit [NeZero R] in
theorem card_ball (o : Site R R) (r : ℕ) : (Compact.ball o r).card ≤ (2*r+1)^2 := by
  unfold Compact.ball square
  refine Finset.card_image_le.trans ?_
  simp [sq]

theorem chart_of_Ecut {n : ℕ} {t : Tests} (ht : t.Valid) (hT : 8*t.T < t.τ^Compact.p)
    {q : Config (Site R R) n} (hq : Ecut t.rate q < 8*t.T) : q ∈ chart t.τ := by
  intro e
  by_contra h
  push Not at h
  have hτ : 0 < t.τ := ht.2.2.2.2.1
  have h1 : t.τ^Compact.p ≤ chord q e^Compact.p :=
    Real.rpow_le_rpow hτ.le h (by norm_num [Compact.p])
  have h2 : chord q e^Compact.p ≤ weightedEnergy t.rate q e.1 := by
    have h3 := Finset.single_le_sum
      (f := fun e' : Bond R => Real.exp (-t.rate*bondDistance e.1 e')*chord q e'^Compact.p)
      (fun e' _ => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _))
      (Finset.mem_univ e)
    have h4 : bondDistance e.1 e = 0 := by simp [bondDistance,siteDist]
    simpa [h4,weightedEnergy] using h3
  have h5 : weightedEnergy t.rate q e.1 ≤ Ecut t.rate q :=
    le_ciSup (Set.finite_range _).bddAbove e.1
  linarith

end Geometry

section Histories
variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem attempt_symm_fix (hd : ∀ j, (d.rules j).Local) (a : Attempt d.rules)
    (r : State X Y n) (x : X) (h : a.2.isSome → d.block x ∉ (d.rules a.1).moving) :
    ((attemptMap a).symm r).1 x = r.1 x := by
  obtain ⟨j,m⟩ := a
  cases m with
  | none => rfl
  | some mark =>
    have h1 := (hd j).2.1 (((d.rules j).map mark).symm r) mark x (h rfl)
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem word_undo_fix (hd : ∀ j, (d.rules j).Local) (g : d.Word) (hg : g.IsHistory d.cap)
    (r : State X Y n) (x : X) (h : d.block x ∉ g.sites) : (g.undo r).1 x = r.1 x := by
  have key : ∀ i : Fin g.1.2.1.val, (g.attempt i).2.isSome →
      d.block x ∉ (d.rules (g.attempt i).1).moving := by
    intro i hi hx
    apply h
    have h1 : (g.1.2.2 i).2 = true := by rw [← (hg.1.2.1 i).2.1]; exact hi
    have h2 : (g.attempt i).1 ∈ g.1.failures := by
      simp only [Shape.failures,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨i,h1,rfl⟩
    have h3 : (g.attempt i).1 ∈ g.1.1 := by
      rw [hg.2.2.1]
      exact Finset.mem_biUnion.2 ⟨_,h2,by simp [neighbours]⟩
    exact Finset.mem_biUnion.2 ⟨_,h3,(hd _).1 hx⟩
  have gen : ∀ (l : List (Attempt d.rules)) (r : State X Y n),
      (∀ a ∈ l, a.2.isSome → d.block x ∉ (d.rules a.1).moving) →
      (l.foldl (fun z a => (attemptMap a).symm z) r).1 x = r.1 x := by
    intro l
    induction l with
    | nil => intro r _; rfl
    | cons a l ih =>
      intro r hl
      rw [List.foldl_cons,ih _ (fun a' ha' => hl a' (List.mem_cons_of_mem _ ha'))]
      exact attempt_symm_fix hd a r x (hl a List.mem_cons_self)
  refine gen _ r ?_
  intro a ha
  rw [List.mem_reverse] at ha
  obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).1 ha
  exact key i

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem mem_memberList {γ : d.Collection} {g : d.Word} (h : g ∈ memberList γ) :
    ∃ j, γ j = Sum.inr g := by
  unfold memberList at h
  obtain ⟨j,-,hj⟩ := List.mem_filterMap.1 h
  exact ⟨j,by simpa [Sum.getRight?_eq_some_iff] using hj⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem collection_undo_fix (hd : ∀ j, (d.rules j).Local) (γ : d.Collection)
    (hγ : Collection.Valid d.cap γ) (r : State X Y n) (x : X)
    (h : ∀ g ∈ memberList γ, d.block x ∉ g.sites) : (Collection.undo γ r).1 x = r.1 x := by
  have gen : ∀ (l : List d.Word) (r : State X Y n),
      (∀ g ∈ l, g.IsHistory d.cap ∧ d.block x ∉ g.sites) →
      (l.foldl (fun z g => g.undo z) r).1 x = r.1 x := by
    intro l
    induction l with
    | nil => intro r _; rfl
    | cons g l ih =>
      intro r hl
      rw [List.foldl_cons,ih _ (fun a' ha' => hl a' (List.mem_cons_of_mem _ ha'))]
      have := hl g List.mem_cons_self
      exact word_undo_fix hd g this.1 r x this.2
  refine gen _ r fun g hg => ⟨?_,h g hg⟩
  obtain ⟨j,hj⟩ := mem_memberList hg
  exact (hγ.1 j g hj).1

end Histories

section Kernels

/-- A measurable family of probability measures with a density of mass one or zero, given on a
measurable set, and mapped by a measurable family of maps, extends to a Markov kernel. -/
theorem exists_kernel {P Ω Z : Type*} [MeasurableSpace P] [MeasurableSpace Ω]
    [MeasurableSpace Z] [Nonempty Z] (Dom : Set P) (hDom : MeasurableSet Dom)
    (J : Dom → Measure Ω) (hJ : Measurable J) (hp : ∀ p, IsProbabilityMeasure (J p))
    (h : Dom × Ω → ℝ≥0∞) (hh : Measurable h) (hfin : ∀ z, h z ≤ 1)
    (G : Dom × Ω → Z) (hG : Measurable G) :
    ∃ κ : Kernel P Z, IsMarkovKernel κ ∧ ∀ p : Dom, 0 < ∫⁻ z, h (p,z) ∂J p →
      κ p = ((J p).withDensity (fun z => h (p,z)/∫⁻ y, h (p,y) ∂J p)).map
        (fun z => G (p,z)) := by
  classical
  let K : Kernel Dom Ω := ⟨J,hJ⟩
  have : IsMarkovKernel K := ⟨hp⟩
  let m : Dom → ℝ≥0∞ := fun p => ∫⁻ z, h (p,z) ∂K p
  have hm : Measurable m := hh.lintegral_kernel_prod_right'
  let k : Dom → Ω → ℝ≥0∞ := fun p z => if m p = 0 then 1 else h (p,z)/m p
  have hk : Measurable (Function.uncurry k) := by
    refine Measurable.ite ?_ measurable_const (hh.div (hm.comp measurable_fst))
    exact (hm.comp measurable_fst) (measurableSet_singleton 0)
  let K₂ : Kernel Dom Ω := K.withDensity k
  have hK₂ : ∀ p, K₂ p = (J p).withDensity (k p) := fun p => Kernel.withDensity_apply K hk p
  have hmfin : ∀ p, m p ≤ 1 := by
    intro p
    calc m p ≤ ∫⁻ _z, 1 ∂K p := lintegral_mono fun z => hfin _
      _ = 1 := by simp
  have hM₂ : IsMarkovKernel K₂ := by
    refine ⟨fun p => ⟨?_⟩⟩
    rw [hK₂,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    by_cases h0 : m p = 0
    · simp [k,h0]
    · have : ∀ z, k p z = h (p,z)/m p := fun z => by simp [k,h0]
      simp_rw [this,ENNReal.div_eq_inv_mul]
      rw [lintegral_const_mul (f := fun z => h (p,z)) _ (hh.comp measurable_prodMk_left)]
      exact ENNReal.inv_mul_cancel h0 (ne_top_of_le_ne_top ENNReal.one_ne_top (hmfin p))
  let K₃ : Kernel Dom Z := (Kernel.id ×ₖ K₂).map G
  have : IsMarkovKernel K₃ := Kernel.IsMarkovKernel.map _ hG
  have hK₃ : ∀ p, K₃ p = (K₂ p).map (fun z => G (p,z)) := by
    intro p
    rw [Kernel.map_apply _ hG,Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,
      Measure.map_map hG measurable_prodMk_left]
    rfl
  let z₀ : Z := Classical.arbitrary Z
  let κ₀ : P → Measure Z := fun p => if hp : p ∈ Dom then K₃ ⟨p,hp⟩ else Measure.dirac z₀
  have hκ₀ : Measurable κ₀ :=
    Measurable.dite (f := fun p : Dom => K₃ p)
      (g := fun _ : (Domᶜ : Set P) => Measure.dirac z₀) K₃.measurable measurable_const hDom
  refine ⟨⟨κ₀,hκ₀⟩,⟨fun p => ?_⟩,fun p hpos => ?_⟩
  · change IsProbabilityMeasure (κ₀ p)
    by_cases h : p ∈ Dom
    · simp only [κ₀,h,dite_eq_left]; infer_instance
    · simp only [κ₀,h,dite_eq_right,not_false_eq_true]; infer_instance
  · change κ₀ p = _
    have h0 : m p ≠ 0 := hpos.ne'
    simp only [κ₀,p.2,dite_eq_left]
    rw [hK₃,hK₂]
    congr 2
    funext z
    simp only [k,h0,ite_false]
    rfl

end Kernels

end SigmaModel.DelPairedReverse
