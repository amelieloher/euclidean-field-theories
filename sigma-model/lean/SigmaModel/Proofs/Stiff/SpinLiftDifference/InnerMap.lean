module

public import SigmaModel.Proofs.Stiff.SpinLiftDifference.Cut
public import SigmaModel.Proofs.Stiff.SpinLiftDifference.Outer

/-!
# The map `(V', z) ↦ (q(V', z), V')` near a field of the chart

`SpinLiftDifference` (P2:L2465, L2684–2691). The spins are sums of products of a function of one
fine coordinate and a function of the coarse field (the prediction or a frame vector), and the
composition `ConditionalData.spinLift` factors through this map near the base point.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace SigmaModel.SpinLiftDifference

open SigmaModel.Compact SigmaModel.Stiff

variable {g : Grid} {d : ℕ}

/-- One fine coordinate as a linear map. -/
noncomputable def readSite (x : g.X) : EuclidCoords g.X d →L[ℝ] Amb d :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ).symm : (Fin d → ℝ) →L[ℝ] Amb d).comp
    (ContinuousLinearMap.pi fun k =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : g.X × Fin d => ℝ) (x, k))

theorem readSite_apply (x : g.X) (z : EuclidCoords g.X d) : readSite x z = euclidSite z x := rfl

/-- The direction which moves the fine coordinate at one site. -/
def fineDir (x : g.X) (w : Amb d) : EuclidCoords g.X d := fun c => if c.1 = x then w c.2 else 0

theorem readSite_fineDir (x x' : g.X) (w : Amb d) :
    readSite x (fineDir x' w) = if x = x' then w else 0 := by
  ext k
  change (if x = x' then w k else 0) = (if x = x' then w else 0) k
  split <;> rfl

variable (D : ConditionalData g d)

/-- The weighted sum of the normalized coarse field at a fine site. -/
noncomputable def predSum (x : g.X) (v : g.Y → Amb (d+1)) : Amb (d+1) :=
  ∑ Y, g.P D.φ D.incoming.K x Y • hat (v Y)

/-- The prediction (`none`) and the moving frame vectors, on the ambient coarse field. -/
noncomputable def frameFun (V : Config g.Y (d+1)) (E : Stiff.Frame d g.X) (x : g.X)
    (o : Option (Fin d)) (v : g.Y → Amb (d+1)) : Amb (d+1) :=
  o.elim (hat (predSum D x v)) fun a =>
    transport (D.pred V x) (hat (predSum D x v)) (E x (EuclideanSpace.single a 1))

/-- The coarse fields near which all the formulas are smooth. -/
def goodSet (V : Config g.Y (d+1)) : Set (g.Y → Amb (d+1)) :=
  {v | (∀ Y, v Y ≠ 0) ∧ (∀ x, predSum D x v ≠ 0) ∧
    ∀ x, 1 + inner ℝ (D.pred V x) (hat (predSum D x v)) ≠ 0}

/-- The spin at one site as a function of the coarse field and the fine coordinates. -/
noncomputable def spinMap (V : Config g.Y (d+1)) (E : Stiff.Frame d g.X) (x : g.X)
    (p : (g.Y → Amb (d+1)) × EuclidCoords g.X d) : Amb (d+1) :=
  ∑ o : Option (Fin d), fineFun D.trunc D.tests.τ o (readSite x p.2) • frameFun D V E x o p.1

/-- The spins at all sites together with the coarse field. -/
noncomputable def innerMap (V : Config g.Y (d+1)) (E : Stiff.Frame d g.X)
    (p : (g.Y → Amb (d+1)) × EuclidCoords g.X d) : g.X ⊕ g.Y → Amb (d+1) :=
  Sum.elim (fun x => spinMap D V E x p) p.1

private theorem hat_cd {n : ℕ} {v : Amb n} (hv : v ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (hat : Amb n → Amb n) v :=
  CompactMinimumTools.hat_contDiffAt hv

private theorem predSum_cd (x : g.X) {v : g.Y → Amb (d+1)} (hv : ∀ Y, v Y ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (predSum D x) v := by
  refine ContDiffAt.sum fun Y _ => ContDiffAt.const_smul _ ?_
  exact ContDiffAt.comp (g := (hat : Amb (d+1) → Amb (d+1)))
    (f := fun w : g.Y → Amb (d+1) => w Y) v (hat_cd (hv Y))
    (contDiff_apply ℝ (Amb (d+1)) Y).contDiffAt

private theorem isOpen_nonzero : IsOpen {v : g.Y → Amb (d+1) | ∀ Y, v Y ≠ 0} := by
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun Y => isOpen_ne.preimage (continuous_apply Y)

theorem isOpen_goodSet (V : Config g.Y (d+1)) : IsOpen (goodSet D V) := by
  rw [isOpen_iff_mem_nhds]
  rintro v ⟨h0, h1, h2⟩
  have hc (x : g.X) : ContinuousAt (predSum D x) v := (predSum_cd D x h0).continuousAt
  have hh (x : g.X) : ContinuousAt (fun w => hat (predSum D x w)) v :=
    (hat_cd (h1 x)).continuousAt.comp (f := predSum D x) (hc x)
  refine Filter.inter_mem (isOpen_nonzero.mem_nhds h0) (Filter.inter_mem ?_ ?_)
  · exact eventually_all.mpr fun x => (hc x).eventually_ne (h1 x)
  · refine eventually_all.mpr fun x => ?_
    have h : ContinuousAt (fun w => 1 + inner ℝ (D.pred V x) (hat (predSum D x w))) v :=
      continuousAt_const.add (continuousAt_const.inner (hh x))
    exact h.eventually_ne (h2 x)

theorem frameFun_contDiffOn (V : Config g.Y (d+1)) (E : Stiff.Frame d g.X) (x : g.X)
    (o : Option (Fin d)) : ContDiffOn ℝ (⊤ : ℕ∞) (frameFun D V E x o) (goodSet D V) := by
  rintro v ⟨h0, h1, h2⟩
  refine ContDiffAt.contDiffWithinAt ?_
  have hh : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => hat (predSum D x w)) v :=
    (hat_cd (h1 x)).comp v (predSum_cd D x h0)
  cases o with
  | none => exact hh
  | some a =>
    change ContDiffAt ℝ (⊤ : ℕ∞) (fun w => E x (EuclideanSpace.single a 1) -
      (inner ℝ (hat (predSum D x w)) (E x (EuclideanSpace.single a 1)) /
        (1 + inner ℝ (D.pred V x) (hat (predSum D x w)))) •
        (D.pred V x + hat (predSum D x w))) v
    have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => D.pred V x + hat (predSum D x w)) v :=
      contDiffAt_const.add hh
    have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun w =>
        inner ℝ (hat (predSum D x w)) (E x (EuclideanSpace.single a 1)) /
          (1 + inner ℝ (D.pred V x) (hat (predSum D x w)))) v :=
      (hh.inner ℝ contDiffAt_const).div
        (contDiffAt_const.add (contDiffAt_const.inner ℝ hh)) (h2 x)
    exact contDiffAt_const.sub (hc.smul hs)

theorem spinMap_contDiffAt (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ ≤ 1) (V : Config g.Y (d+1))
    (E : Stiff.Frame d g.X) (x : g.X) {p : (g.Y → Amb (d+1)) × EuclidCoords g.X d}
    (hp : p.1 ∈ goodSet D V) : ContDiffAt ℝ (⊤ : ℕ∞) (spinMap D V E x) p := by
  have h (o : Option (Fin d)) : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        fineFun D.trunc D.tests.τ o (readSite x q.2) • frameFun D V E x o q.1) p := by
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        fineFun D.trunc D.tests.τ o (readSite x q.2)) p :=
      ((fineFun_smooth D.trunc hτ hτ1 o).comp ((readSite x).contDiff.comp contDiff_snd)).contDiffAt
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        frameFun D V E x o q.1) p :=
      ((frameFun_contDiffOn D V E x o).contDiffAt ((isOpen_goodSet D V).mem_nhds hp)).comp p
        contDiffAt_fst
    exact h1.smul h2
  exact ContDiffAt.sum fun o _ => h o

theorem innerMap_contDiffAt (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ ≤ 1) (V : Config g.Y (d+1))
    (E : Stiff.Frame d g.X) {p : (g.Y → Amb (d+1)) × EuclidCoords g.X d}
    (hp : p.1 ∈ goodSet D V) : ContDiffAt ℝ (⊤ : ℕ∞) (innerMap D V E) p := by
  refine contDiffAt_pi.mpr fun a => ?_
  cases a with
  | inl x => exact spinMap_contDiffAt D hτ hτ1 V E x hp
  | inr Y => exact (contDiff_apply ℝ (Amb (d+1)) Y).contDiffAt.comp p contDiffAt_fst

/-- The coarse field of norm one field. -/
noncomputable def unitField {v : g.Y → Amb (d+1)} (hv : ∀ Y, v Y ≠ 0) : Config g.Y (d+1) :=
  fun Y => unitSpin (v Y) (hv Y)

theorem pred_unitField {v : g.Y → Amb (d+1)} (hv : ∀ Y, v Y ≠ 0) (x : g.X) :
    D.pred (unitField hv) x = hat (predSum D x v) := rfl

theorem frameFun_none_eq {V : Config g.Y (d+1)} {E : Stiff.Frame d g.X} {x : g.X}
    {v : g.Y → Amb (d+1)} (hv : v ∈ goodSet D V) :
    normalizedExtension (fun V' => D.pred V' x) v = frameFun D V E x none v := by
  unfold normalizedExtension
  rw [dite_eq_left hv.1]
  rfl

theorem frameFun_some_eq {V : Config g.Y (d+1)} {E : Stiff.Frame d g.X} {x : g.X} (a : Fin d)
    {v : g.Y → Amb (d+1)} (hv : v ∈ goodSet D V) :
    normalizedExtension (fun V' => D.localFrame V E V' x (EuclideanSpace.single a 1)) v =
      frameFun D V E x (some a) v := by
  unfold normalizedExtension
  rw [dite_eq_left hv.1]
  rfl

theorem spinMap_eq_q {V : Config g.Y (d+1)} {E : Stiff.Frame d g.X}
    (hE : Stiff.IsFrame (D.pred V) E) {v : g.Y → Amb (d+1)} (hv : ∀ Y, v Y ≠ 0) (x : g.X)
    (z : EuclidCoords g.X d) :
    spinMap D V E x (v, z) =
      D.q (unitField hv) (D.localFrame V E (unitField hv)) z x := by
  obtain ⟨e, he⟩ := (hE x).2.1
  set u : Amb d := cutCoord D.trunc D.tests.τ (euclidSite z x) with hu
  have hsum : u = ∑ a, u a • EuclideanSpace.single a (1 : ℝ) := by
    have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr u
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using h.symm
  obtain ⟨T, hTa⟩ : ∃ T : Amb (d+1) →L[ℝ] Amb (d+1),
      ∀ w, transport (D.pred V x) (hat (predSum D x v)) w = T w :=
    ⟨ContinuousLinearMap.id ℝ _ -
      ((1 + inner ℝ (D.pred V x) (hat (predSum D x v)))⁻¹ •
        innerSL ℝ (hat (predSum D x v))).smulRight (D.pred V x + hat (predSum D x v)),
      fun w => by simp [transport, div_eq_inv_mul]⟩
  have hlin : transport (D.pred V x) (hat (predSum D x v)) (E x u) =
      ∑ a, u a • transport (D.pred V x) (hat (predSum D x v))
        (E x (EuclideanSpace.single a 1)) := by
    simp only [hTa, he]
    conv_lhs => rw [hsum]
    simp only [map_sum, map_smul]
  change spinMap D V E x (v, z) = Real.sqrt (1 - ‖u‖ ^ 2) • hat (predSum D x v) +
    transport (D.pred V x) (hat (predSum D x v)) (E x u)
  rw [hlin, spinMap, Fintype.sum_option]
  rfl

theorem transport_self {n : ℕ} {T w : Amb n} (h : inner ℝ T w = 0) : transport T T w = w := by
  rw [transport, h, zero_div, zero_smul, sub_zero]

/-- The data at the base field. -/
structure Base (V : Config g.Y (d+1)) (E : Stiff.Frame d g.X) : Prop where
  frame : Stiff.IsFrame (D.pred V) E
  ne : ∀ x, g.predict D.φ D.incoming.K V x ≠ 0

theorem predSum_base (V : Config g.Y (d+1)) (x : g.X) :
    predSum D x (fun Y => (V Y : Amb (d+1))) = g.predict D.φ D.incoming.K V x := by
  unfold predSum Grid.predict
  refine Finset.sum_congr rfl fun Y _ => ?_
  have h : ‖(V Y : Amb (d+1))‖ = 1 := by simp
  rw [hat, h, inv_one, one_smul]

variable {D}

theorem Base.norm_pred {V : Config g.Y (d+1)} {E : Stiff.Frame d g.X} (h : Base D V E)
    (x : g.X) : ‖D.pred V x‖ = 1 := (h.frame x).1

theorem Base.mem {V : Config g.Y (d+1)} {E : Stiff.Frame d g.X} (h : Base D V E) :
    (fun Y => (V Y : Amb (d+1))) ∈ goodSet D V := by
  have h1 : ∀ x, hat (predSum D x fun Y => (V Y : Amb (d+1))) = D.pred V x := by
    intro x
    rw [predSum_base]
    rfl
  refine ⟨fun Y => ?_, fun x => ?_, fun x => ?_⟩
  · intro hc
    change (V Y : Amb (d+1)) = 0 at hc
    have h2 : ‖(V Y : Amb (d+1))‖ = 1 := by simp
    rw [hc, norm_zero] at h2
    exact zero_ne_one h2
  · rw [predSum_base]
    exact h.ne x
  · rw [h1, real_inner_self_eq_norm_sq, h.norm_pred]
    norm_num

theorem Base.unitField_eq {V : Config g.Y (d+1)}
    (hv : ∀ Y, (V Y : Amb (d+1)) ≠ 0) : unitField hv = V := by
  funext Y
  apply Subtype.ext
  change ‖(V Y : Amb (d+1))‖⁻¹ • (V Y : Amb (d+1)) = V Y
  have h : ‖(V Y : Amb (d+1))‖ = 1 := by simp
  rw [h, inv_one, one_smul]

theorem Base.spinMap_eq {V : Config g.Y (d+1)} {E : Stiff.Frame d g.X} (h : Base D V E)
    (x : g.X) (z : EuclidCoords g.X d) :
    spinMap D V E x (fun Y => (V Y : Amb (d+1)), z) = D.q V E z x := by
  rw [spinMap_eq_q D h.frame h.mem.1 x z, Base.unitField_eq]
  have he : D.localFrame V E V = E := by
    funext y u
    exact transport_self ((h.frame y).2.2 u)
  rw [he]

/-- `spinLift` factors through the inner map near the base point. -/
theorem Base.spinLift_eventuallyEq {V : Config g.Y (d+1)} {E : Stiff.Frame d g.X}
    (h : Base D V E) (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ ≤ 1)
    (F : Config g.X (d+1) × Config g.Y (d+1) → ℝ) (z : EuclidCoords g.X d)
    (hq : ∀ x, ‖D.q V E z x‖ = 1) :
    (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' => D.spinLift V E F V' p.2) p.1)
      =ᶠ[𝓝 (fun Y => (V Y : Amb (d+1)), z)] outerFun F ∘ innerMap D V E := by
  set p₀ : (g.Y → Amb (d+1)) × EuclidCoords g.X d := (fun Y => (V Y : Amb (d+1)), z) with hp₀
  have hg : ∀ᶠ p in 𝓝 p₀, p.1 ∈ goodSet D V :=
    continuous_fst.continuousAt.eventually ((isOpen_goodSet D V).mem_nhds h.mem)
  have hs : ∀ᶠ p in 𝓝 p₀, ∀ x, spinMap D V E x p ≠ 0 := by
    refine eventually_all.mpr fun x => ?_
    refine (spinMap_contDiffAt D hτ hτ1 V E x h.mem).continuousAt.eventually_ne ?_
    intro hc
    have h1 := hq x
    rw [← h.spinMap_eq x z, hc, norm_zero] at h1
    exact zero_ne_one h1
  filter_upwards [hg, hs] with p hp hsp
  have hq' (x : g.X) : D.q (unitField hp.1) (D.localFrame V E (unitField hp.1)) p.2 x =
      spinMap D V E x p := (spinMap_eq_q D h.frame hp.1 x p.2).symm
  have hne : ∀ a, innerMap D V E p a ≠ 0 := by
    rintro (x | Y)
    · exact hsp x
    · exact hp.1 Y
  have hqne : ∀ x, D.q (unitField hp.1) (D.localFrame V E (unitField hp.1)) p.2 x ≠ 0 :=
    fun x => by
      rw [hq']
      exact hsp x
  change normalizedExtension (fun V' => D.spinLift V E F V' p.2) p.1 =
    normalizedExtension (F ∘ splitState) (innerMap D V E p)
  unfold normalizedExtension
  rw [dite_eq_left hp.1, dite_eq_left hne]
  change D.spinLift V E F (unitField hp.1) p.2 = _
  unfold ConditionalData.spinLift normalizedExtension
  rw [dite_eq_left hqne]
  change F (_, unitField hp.1) = F (splitState _)
  congr 1
  refine Prod.ext (funext fun x => Subtype.ext ?_) rfl
  change hat (D.q (unitField hp.1) (D.localFrame V E (unitField hp.1)) p.2 x) =
    hat (spinMap D V E x p)
  rw [hq']

end SigmaModel.SpinLiftDifference
