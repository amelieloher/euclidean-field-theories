module

public import SigmaModel.Proofs.Spin.Source.SharpRows
public import SigmaModel.Proofs.Spin.Source.AuxVarianceGeometry
public import SigmaModel.Proofs.Tools.TorusDist.Distance

/-! L3673 and L3688. A shortest representative of the second centre places
both mass-restored rows in one lifted square. -/

public section

namespace SigmaModel.SpinCovarianceProof

open ObsTorus SpinSource SpinContraction

theorem mem_window_of_norm {o y : Lattice} {r : ℕ} (h : euclNorm (y-o) ≤ r) :
    y ∈ spinWindow o r := by
  simp only [spinWindow,Fintype.mem_piFinset,Finset.mem_Icc]
  intro j
  have hj := (coord_abs_le (y-o) j).trans h
  rw [Pi.sub_apply,Int.cast_sub,abs_le] at hj
  constructor
  · exact_mod_cast (show (o j:ℝ)-r ≤ (y j:ℝ) by linarith [hj.1])
  · exact_mod_cast (show (y j:ℝ) ≤ (o j:ℝ)+r by linarith [hj.2])

theorem sharp_support_distance {o : Lattice} {r : ℕ} (x : spinWindow o r)
    (hx : x.1 = o) (p : Lattice → ℝ) (y : spinWindow o r)
    (hy : spinSharp x r p y ≠ 0) : euclNorm (y.1-o) ≤ (r:ℝ)/10 := by
  by_cases hyx : y = x
  · rw [hyx,hx]
    simp [euclNorm]
    positivity
  by_contra! hd
  apply hy
  simp [spinSharp,hyx,hx,not_le.mpr hd]

/-- A near sharp row transferred to the common window. The transfer changes
only the labels of its nonzero entries. -/
theorem near_window_row {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G) (o o' : Lattice) (r : ℕ)
    (hr : T.dist (T.proj o) (T.proj o') ≤ (r:ℝ)/2)
    (x : spinWindow o' r) (hx : x.1 = o') (p : Lattice → ℝ)
    (c B : ℝ) (hc : 0 < c) (hp : StarLe c o' p B) (hm : HasSum p 1) :
    ∃ y : spinWindow o r, ∃ q : spinWindow o r → ℝ,
      T.proj y.1 = T.proj o' ∧ euclNorm (y.1-o) = T.dist (T.proj o) (T.proj o') ∧
      (∑ v, q v) = 1 ∧
      (∑ v, Real.exp (c*euclNorm (v.1-y.1))*|q v|) ≤ 1+2*B ∧
      (∀ v, q v ≠ 0 → euclNorm (v.1-y.1) ≤ (r:ℝ)/10) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (f : G → E),
        (∑ v, q v • f (T.proj v.1)) =
          ∑ v : spinWindow o' r, spinSharp x r p v • f (T.proj v.1) := by
  classical
  obtain ⟨t,ht,htd⟩ := exists_shortest T (T.proj o) (T.proj o')
  let a := o+t
  have ha : T.proj a = T.proj o' := by dsimp [a]; rw [map_add,ht]; abel
  have had : euclNorm (a-o) = T.dist (T.proj o) (T.proj o') := by
    rw [show a-o = t by dsimp [a]; abel,htd]
  have ham : a ∈ spinWindow o r :=
    mem_window_of_norm (had.trans_le (hr.trans (by linarith [Nat.cast_nonneg (α := ℝ) r])))
  let y : spinWindow o r := ⟨a,ham⟩
  let s := spinSharp x r p
  have hnear (v : spinWindow o' r) (hv : s v ≠ 0) : a+(v.1-o') ∈ spinWindow o r := by
    apply mem_window_of_norm
    rw [show a+(v.1-o')-o = (a-o)+(v.1-o') by abel]
    have h := euclNorm_add_le (a-o) (v.1-o')
    have ht := sharp_support_distance x hx p v hv
    linarith only [h,had,hr,ht,Nat.cast_nonneg (α := ℝ) r]
  let ι : spinWindow o' r → spinWindow o r := fun v =>
    if h : s v ≠ 0 then ⟨a+(v.1-o'),hnear v h⟩ else y
  have hι (v : spinWindow o' r) : c*euclNorm ((ι v).1-y.1) ≤ c*euclNorm (v.1-x.1) := by
    unfold ι
    split
    · change c*euclNorm (a+(v.1-o')-a) ≤ _
      rw [show a+(v.1-o')-a = v.1-o' by abel,hx]
    · change c*euclNorm (a-a) ≤ _
      simp [euclNorm]
      have := euclNorm_nonneg (v.1-x.1)
      positivity
  have hbudget := sharp_exponential_mass (r := (r:ℝ)) x hc (by rwa [hx]) hm
  obtain ⟨q,hq,hqb,hread⟩ := finite_row_pushforward s ι (fun v => euclNorm (v.1-x.1))
    (fun v => euclNorm (v.1-y.1)) c (1+2*B) hι hbudget
  refine ⟨y,q,ha,had,hq.trans (SpinLinearBounds.sharp_mass x r hm),hqb,?_,?_⟩
  · intro v hv
    by_contra! hfar
    let f : spinWindow o r → ℝ := fun u => if u = v then 1 else 0
    have hh := hread f
    simp only [smul_eq_mul,f,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true] at hh
    apply hv
    rw [hh]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hu : s u = 0
    · simp [hu]
    · have hne : ι u ≠ v := by
        intro huv
        have h := sharp_support_distance x hx p u hu
        have he : (ι u).1-y.1 = u.1-o' := by
          simp only [ι,dite_eq_left hu,y]
          abel
        rw [← he,huv] at h
        linarith
      simp [hne]
  · intro E _ _ _ f
    rw [hread (fun v => f (T.proj v.1))]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : s v = 0
    · simp [hv,s]
    · have he : T.proj (ι v).1 = T.proj v.1 := by
        simp only [ι,dite_eq_left hv,map_add,map_sub,ha]
        abel
      rw [he]

end SigmaModel.SpinCovarianceProof
