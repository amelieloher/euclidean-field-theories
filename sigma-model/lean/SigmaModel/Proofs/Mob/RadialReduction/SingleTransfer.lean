module

public import SigmaModel.Proofs.Mob.RadialReduction.GroupTransfer

/-!
# Single-window prediction after the merger
L5196–L5218, L5222–L5240. After all slots are in one group,
the actual radius is halved at every successive prediction.
-/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped Matrix ENNReal NNReal

noncomputable section

/-- A local read in a fixed tensor coordinate. -/
@[expose] def local_read {G : Type} [AddCommGroup G] {n l R : ℕ}
    {o : Lattice} {m : ℝ} (T : Periods G)
    (F : LocalTest (spinWindow o R) n l 1 m) (z : Lattice) (J : Fin l → Fin n)
    (q : G → Amb n) : ℝ :=
  F.test (fun y => q (T.proj (z+y.1))) J

theorem local_read_smooth {G : Type} [Fintype G] [AddCommGroup G]
    {n l R : ℕ} {o : Lattice} {m : ℝ} (T : Periods G)
    (F : LocalTest (spinWindow o R) n l 1 m) (z : Lattice) (J : Fin l → Fin n) :
    SpinCOne (local_read T F z J) :=
  SpinErrorFieldsBounds.restrict_cOne
    (fun y : spinWindow o R => T.proj (z+y.1)) _
    (SpinPredictionBounds.coordinate_test F.test F.smooth J).1

open Classical in
private theorem local_read_derivative {G : Type} [Fintype G] [DecidableEq G]
    [AddCommGroup G] {n l R : ℕ} {o : Lattice} {m : ℝ}
    (hm : 0 ≤ m) (T : Periods G) (F : LocalTest (spinWindow o R) n l 1 m)
    (z : Lattice) (J : Fin l → Fin n)
    (hI : Function.Injective (fun y : spinWindow o R => T.proj (z+y.1)))
    (q : Config G n) (x : G) :
    (spinSiteDeriv (local_read T F z J) q x).toReal ≤
      if x ∈ (spinWindow o R).image (fun y => T.proj (z+y)) then m else 0 := by
  let ι := fun y : spinWindow o R => T.proj (z+y.1)
  let f := fun q => F.test q J
  have hc := SpinPredictionBounds.coordinate_test F.test F.smooth J
  have hd := SpinErrorFieldsBounds.siteDeriv_restrict_le ι f hc.1 q x
    (fun _ => m) (fun _ => hm)
    (fun y => (hc.2 (fun t => q (ι t)) y).trans (F.derivative _ _))
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => hm)] at ht
  refine ht.trans ?_
  by_cases hx : x ∈ (spinWindow o R).image (fun y => T.proj (z+y))
  · rw [ite_eq_left hx,Finset.sum_const,nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun y => ι y = x)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      exact hI ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    exact mul_le_of_le_one_left hm (by exact_mod_cast hcard)
  · have hempty : Finset.univ.filter (fun y => ι y = x) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hx (Finset.mem_image.mpr ⟨y.1,y.2,(Finset.mem_filter.mp hy).2⟩)
    rw [ite_eq_right hx,hempty,Finset.sum_empty]

open Classical in
/-- Average the transfer of one local test, with its reduced output radius. -/
theorem single_transfer_step (p : ℝ≥0) (hp : 2 ≤ p) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {n l L i r R' : ℕ} [NeZero L] (_hn : 3 ≤ n)
      {X : TorusChain} {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ}
      (_hX : X.IsCompatible g (i+1)) (_hr : ∀ j < i+1, (g j).IsRegular Ag ∧ 0 < b j)
      (o : Lattice) (m : ℝ) (_hm : 0 ≤ m)
      (_hb : 1 < b (i+1)) (_hbi : 0 < b i)
      (F : LocalTest (spinWindow o r) n l 1 m)
      (P : LocalPrediction n l L r R' (g i) o (b i))
      (_hpred : LocalPrediction.Valid P (b (i+1)) m F)
      (s : Finset Lattice), 0 < s.card →
      ∀ (z : Lattice → Lattice) (J : Fin l → Fin n) (Cd acc T Q : ℝ),
      0 ≤ Cd → 0 ≤ T → 0 ≤ Q →
      (∀ x ∈ s, Set.InjOn (fun y => (X.per i).proj ((g i).mat *ᵥ z x+y))
        (spinWindow o r)) →
      (∀ x ∈ s, RadiusFieldTransferAt X g b β (i := i)
        (spinWindow (o+(g i).mat *ᵥ z x) r)
        (spinWindow ((g i).index (o+(g i).mat *ᵥ z x)) R')
        (o+(g i).mat *ᵥ z x) P.1 p Cd acc) →
      (∀ x ∈ s, ((X.spinJoint (n := n) g b β i).map Prod.snd)
        {V | ¬spinGood (b (i+1)) 1 (spinRestrict (X.per (i+1))
          (spinWindow ((g i).index o+z x) R') V)}^(p:ℝ)⁻¹ ≤ ENNReal.ofReal T) →
      (∑ y : X.Grp i, ((s.filter fun x => y ∈ (spinWindow o (6*r)).image
        (fun y => (X.per i).proj ((g i).mat *ᵥ z x+y))).card:ℝ)^2 ≤ (s.card:ℝ)*Q^2) →
      eLpNorm (fun q : Config (X.Grp i) n × Config (X.Grp (i+1)) n =>
        (s.card:ℝ)⁻¹ * ∑ x ∈ s,
          (local_read (X.per i) F ((g i).mat *ᵥ z x) J (ambientConfig q.1) -
          local_read (X.per (i+1)) P.2.2 (z x) J (ambientConfig q.2)))
        (p:ℝ≥0∞) (X.spinJoint g b β i) ≤ ENNReal.ofReal
          (C₀*(Real.sqrt ((Cd*spinNoise (b i)^2*(spinWindow o r).card*m)*m)*Q /
            Real.sqrt s.card + (Cd*(b i)^(-acc)*(1+m)+2*T))) := by
  classical
  obtain ⟨C₀,hC₀,havg⟩ := averaged_product_defect p hp
  refine ⟨C₀,hC₀,?_⟩
  intro n l L i r R' _ hn X g b β Ag hX hr o m hm hb hbi F P hpred
    s hs z J Cd acc T Q hCd hT hQ hI hdiv htail hcount
  let μ := X.spinJoint (n := n) g b β i
  let : IsProbabilityMeasure μ := SpinErrorFieldsBounds.joint_probability hn hX hr
  let S := fun x => (spinWindow o (6*r)).image (fun y => (X.per i).proj ((g i).mat *ᵥ z x+y))
  let F₀ := fun x => local_read (X.per i) F ((g i).mat *ᵥ z x) J
  let G₀ := fun x (v : Config (X.Grp (i+1)) n) =>
    local_read (X.per (i+1)) P.2.2 (z x) J (ambientConfig v)
  let U := Cd*spinNoise (b i)^2*(spinWindow o r).card*m
  let E := Cd*(b i)^(-acc)*(1+m)+2*T
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨hgeom,hnoise,hσ,hsmall,hformula⟩ := hpred
  have hfield (x : Lattice) (hx : x ∈ s) :=
    shifted_transfer ((hr i (by omega)).1.lawful)
      P.1 o (z x) P.2.1 hm hbi.le F P.2.2 hformula hgeom p
      ((by norm_num : (1:ℝ≥0) ≤ 2).trans hp) hCd hT hb hbi
      hnoise hσ hsmall (hdiv x hx) (htail x hx) J
  choose u err hu he hw hf using hfield
  let u' := fun x => if hx : x ∈ s then u x hx else 0
  let err' := fun x => if hx : x ∈ s then err x hx else 0
  have hh := havg μ (X.locBelow g b β i) (spin_joint_fubini hn hX hr) s hs S
    (fun _ => ({()} : Finset Unit)) (fun x _ => F₀ x) (fun x _ => G₀ x)
    (fun x _ => u' x) (fun x _ => err' x)
    (fun x _ y => if y ∈ S x then U else 0) (fun _ _ => E) U m E Q hU hm hE hQ
  simp only [Finset.prod_singleton,Finset.sum_singleton] at hh
  apply hh
  · intro x _ _ _
    exact local_read_smooth _ _ _ _
  · intro x _ _ _
    exact (SpinPredictionBounds.continuous_config (local_read_smooth _ _ _ _)).stronglyMeasurable
  · intro x hx _ _
    simpa [u',hx] using hu x hx
  · intro x _ _ _ v
    exact (PiLp.norm_apply_le _ _).trans (F.bound (fun y => v ((X.per i).proj (_+y.1))))
  · intro x _ _ _ v
    exact (PiLp.norm_apply_le _ _).trans (P.2.2.bound (fun y => v ((X.per (i+1)).proj (_+y.1))))
  · intro x hx _ _ v
    simpa only [u',err',dite_eq_left hx,F₀,G₀,local_read,ambientConfig,add_comm] using hw x hx v
  · intro x hx _ _ q y
    simp only [u',dite_eq_left hx]
    by_cases hy : y ∈ S x
    · rw [ite_eq_left hy]
      exact (hf x hx q.1 q.2 y).2
    · rw [ite_eq_right hy]
      have hno : y ∉ (spinWindow (o+(g i).mat *ᵥ z x) (6*r)).image (X.per i).proj := by
        intro he
        apply hy
        obtain ⟨v,hv,hve⟩ := Finset.mem_image.mp he
        let w := (windowShift o ((g i).mat *ᵥ z x) (6*r)).symm ⟨v,hv⟩
        refine Finset.mem_image.mpr ⟨w.1,w.2,?_⟩
        simp only [w,windowShift_symm_val]
        rw [show (g i).mat *ᵥ z x + (v-(g i).mat *ᵥ z x) = v by abel,hve]
      rw [(hf x hx q.1 q.2 y).1 hno,norm_zero]
  · intro x hx _ _
    exact ⟨hE,by simpa only [err',dite_eq_left hx] using he x hx⟩
  · intro _ _ a _ c _ hne
    exact (hne (Subsingleton.elim a c)).elim
  · intro _ _
    exact le_rfl
  · intro _ _ _
    exact le_rfl
  · intro x hx v y
    have hi : Function.Injective (fun y : spinWindow o r => (X.per i).proj
        ((g i).mat *ᵥ z x+y.1)) := fun a b h => Subtype.ext (hI x hx a.2 b.2 h)
    refine (local_read_derivative hm _ _ _ _ hi v y).trans ?_
    by_cases hy : y ∈ S x
    · rw [ite_eq_left hy]
      split <;> linarith
    · rw [ite_eq_right hy,ite_eq_right]
      intro hz
      apply hy
      obtain ⟨w,hw,hwe⟩ := Finset.mem_image.mp hz
      refine Finset.mem_image.mpr ⟨w,?_,hwe⟩
      simp only [spinWindow,Fintype.mem_piFinset,Finset.mem_Icc] at hw ⊢
      intro j
      have hh := hw j
      push_cast at *
      omega
  · exact hcount

end

end SigmaModel.MobRadialReduction

