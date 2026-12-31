module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.Volume
public import YMFlow.Lib.LatticeSym.LatticeSym03
public import YMFlow.Lib.Torus.Torus01

/-!
# YMFlow.Lib.Haar.RJ1

Library subject `Haar`: shared declarations and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.CondExp.Chain`
- `YMFlow.M1.Proofs.CondExp.Dist`
- `YMFlow.M1.Proofs.CondExp.Field`
- `YMFlow.M1.Proofs.CondExp.Fbar`
- `YMFlow.M1.Proofs.CondExp.Hfun`
- `YMFlow.M1.Proofs.CondExp.Kernel`
- `YMFlow.M1.Proofs.CondExp.Local`
- `YMFlow.M1.Proofs.CondExp.Mix`
- `YMFlow.M1.Proofs.CondExp.Parts`
- `YMFlow.M1.Proofs.CondExp.Pi`
- `YMFlow.M1.Proofs.CondExp.Setup`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Haar

open MeasureTheory ProbabilityTheory
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem isBounded_integral {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : β × α → ℝ} (hf : IsBoundedBorel f) :
    IsBoundedBorel fun y => ∫ x, f (y, x) ∂μ := by
  obtain ⟨hm, C, hC⟩ := hf
  refine ⟨(hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable, C, fun y => ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f (y, x)) (C := C)
    (Filter.Eventually.of_forall fun x => by simpa using hC (y, x))
  simpa using this

theorem integrable_of_bdd {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : IsBoundedBorel f) : Integrable f μ := by
  obtain ⟨hm, C, hC⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by simpa using hC x)

theorem mulBB {α : Type} [MeasurableSpace α] {f g : α → ℝ} (hf : IsBoundedBorel f)
    (hg : IsBoundedBorel g) : IsBoundedBorel fun x => f x * g x := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨hm', C', hC'⟩ := hg
  refine ⟨hm.mul hm', C * C', fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC x) (hC' x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory ProbabilityTheory
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}
variable (F : Flow K)

theorem chainAgree_refl (S : Set (Pt (Torus (F.side 0)))) :
    ∀ (j : ℕ) (x : F.chainSpace j), F.chainAgree S j x x
  | 0, _ => fun _ _ => rfl
  | j + 1, x => ⟨chainAgree_refl S j x.1, fun _ _ => rfl, fun _ _ => rfl⟩

theorem chainFrom_zero_integral {f : F.chainSpace 0 → ℝ} (hf : IsBoundedBorel f) (U : F.chainSpace 0) :
    ∫ x, f x ∂F.chainFrom 0 U = f U := by
  have : F.chainFrom 0 U = (Measure.dirac (U : F.chainSpace 0)) := rfl
  rw [this]
  exact integral_dirac' f U hf.1.stronglyMeasurable

/-- The integral of a bounded Borel function attached to `S` depends on `U` only through the links of
`U` with base point in `S`. -/
theorem chainFrom_integral_congr (S : Set (Pt (Torus (F.side 0)))) :
    ∀ (j : ℕ) (f : F.chainSpace j → ℝ), IsBoundedBorel f →
      (∀ x x', F.chainAgree S j x x' → f x = f x') →
      ∀ U U' : Field (Torus (F.side 0)) (SU N), (∀ e : Link (Torus (F.side 0)), e.1 ∈ S → U e = U' e) →
        ∫ x, f x ∂F.chainFrom j U = ∫ x, f x ∂F.chainFrom j U'
  | 0, f, hb, hf, U, U', hU => by
      rw [chainFrom_zero_integral F hb, chainFrom_zero_integral F hb]
      exact hf _ _ hU
  | j + 1, f, hb, hf, U, U', hU => by
      change ∫ x, f x ∂((F.chainFrom j U).prod ((noiseField N (F.side (j + 1)) (F.βs j)).prod
        (omegaLaw (F.side (j + 1))))) = ∫ x, f x ∂((F.chainFrom j U').prod
          ((noiseField N (F.side (j + 1)) (F.βs j)).prod (omegaLaw (F.side (j + 1)))))
      rw [integral_prod_symm _ (integrable_of_bdd _ hb), integral_prod_symm _ (integrable_of_bdd _ hb)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      exact chainFrom_integral_congr S j (fun x => f (x, w))
        ⟨hb.1.comp measurable_prodMk_right, hb.2.choose, fun x => hb.2.choose_spec _⟩
        (fun x x' h => hf _ _ ⟨h, fun _ _ => rfl, fun _ _ => rfl⟩) U U' hU

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

variable {s : ℕ+}

theorem cabs_torus_natCast_of_le_half (n : ℕ) (h : n ≤ (s : ℕ) / 2) :
    CoordAbs.cabs ((n : ℕ) : Torus s) = n := by
  change (ZMod.valMinAbs ((n : ℕ) : ZMod (s : ℕ))).natAbs = n
  rw [ZMod.valMinAbs_natCast_of_le_half h]
  simp

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory
variable {N : ℕ}

/-- `F_j` of the periodic extension is invariant under gauge transformations. -/
theorem plaqFn_periodic_gauge (L : ℕ+) (j : ℕ) (g : Gauge (Torus L) N) (V : Field (Torus L) (SU N)) :
    plaqFn j (periodic L (gaugeAct g V)) = plaqFn j (periodic L V) := by
  unfold plaqFn
  rw [YMFlow.Lib.Torus.periodic_gaugeAct, YMFlow.Lib.Misc.hol_gaugeAct, rho_conj]

theorem hol_translate {R : Type} [CommRing R] (y : Pt R) (W : Field R (SU N)) (p : Plaq R) :
    hol (translate y W) p = hol W (p.1 + y, p.2) := by
  simp only [hol, translate]
  rw [add_right_comm p.1 (unit p.2.1.1) y, add_right_comm p.1 (unit p.2.1.2) y]

/-- `F_R = F_0 ∘ θ_{R e_4}`. -/
theorem plaqFn_translate (R : ℕ) (W : Field ℤ (SU N)) :
    plaqFn R W = plaqFn 0 (translate ((R : ℤ) • unit (3 : Dir)) W) := by
  unfold plaqFn
  rw [hol_translate]
  simp [plaqJ]

theorem measurable_plaqFn_periodic (L : ℕ+) (j : ℕ) :
    Measurable fun V : Field (Torus L) (SU N) => plaqFn j (periodic L V) := by
  have : Continuous fun V : Field (Torus L) (SU N) => plaqFn j (periodic L V) := by
    unfold plaqFn hol periodic
    exact (continuous_rho N).comp (by fun_prop)
  exact this.measurable

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory ProbabilityTheory
open YMFlow.CondExp (Fbar hgt Y0 y4)
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem Fbar_eq (F : Flow K) (M : ℕ) (hM : F.Def M) (hG : Joint.Given F M hM) (j : ℕ)
    (U : Field (Torus (F.side 0)) (SU N)) :
    Fbar F M hM j U = ∫ x, plaqFn j (periodic (F.side M) (F.chainU M hM x)) ∂F.chainFrom M U := by
  unfold Fbar
  rw [hG.1 U]
  exact integral_map (Flow.measurable_chainU F M hM).aemeasurable
    (measurable_plaqFn_periodic (F.side M) j).aestronglyMeasurable

theorem measurable_Fbar (F : Flow K) (M : ℕ) (hM : F.Def M) (j : ℕ) :
    Measurable (Fbar F M hM j) := by
  let κ : Kernel (Field (Torus (F.side 0)) (SU N)) (Field (Torus (F.side M)) (SU N)) :=
    ⟨F.kernelFrom0 M hM, Flow.measurable_kernelFrom0 F M hM⟩
  exact ((measurable_plaqFn_periodic (F.side M) j).stronglyMeasurable.integral_kernel
    (κ := κ)).measurable

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory
variable {N : ℕ}

theorem plaqFn_mem (j : ℕ) (W : Field ℤ (SU N)) : 0 ≤ plaqFn j W ∧ plaqFn j W ≤ 2 :=
  rho_mem_Icc _

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory ProbabilityTheory
open YMFlow.CondExp (Fbar hgt Y0 y4)
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The function `V ↦ F_j(per V)` of the fields of `Λ_M` as a function of the chain variables. -/
theorem isBounded_plaq (F : Flow K) (M : ℕ) (hM : F.Def M) (j : ℕ) :
    IsBoundedBorel fun x : F.chainSpace M => plaqFn j (periodic (F.side M) (F.chainU M hM x)) :=
  ⟨(measurable_plaqFn_periodic (F.side M) j).comp (Flow.measurable_chainU F M hM), 2,
    fun x => by
      obtain ⟨h0, h2⟩ := plaqFn_mem j (periodic (F.side M) (F.chainU M hM x))
      rw [abs_of_nonneg h0]
      exact h2⟩

theorem Fbar_mem (F : Flow K) (M : ℕ) (hM : F.Def M) (hG : Joint.Given F M hM) (j : ℕ)
    (U : Field (Torus (F.side 0)) (SU N)) : 0 ≤ Fbar F M hM j U ∧ Fbar F M hM j U ≤ 2 := by
  rw [Fbar_eq F M hM hG]
  refine ⟨integral_nonneg fun x => (plaqFn_mem _ _).1, ?_⟩
  have h := integral_mono (μ := F.chainFrom M U) (integrable_of_bdd _ (isBounded_plaq F M hM j))
    (integrable_const (2 : ℝ)) (fun x => (plaqFn_mem j (periodic (F.side M) (F.chainU M hM x))).2)
  simpa using h

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open YMFlow.CondExp (Y0)
open YMFlow.InfVol (restr gaugeY GaugeInvY)
variable {N : ℕ}

theorem endpoint_coord_le {h : ℕ} {x : Pt ℤ} (hx : ∃ e ∈ Y0 h, x = e.1 ∨ x = e.tgt) (i : Dir) :
    (x i).natAbs ≤ h := by
  obtain ⟨e, he, rfl | rfl⟩ := hx
  · have := (Finset.mem_filter.1 he).1
    simp only [ballLinks, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc] at this
    have h1 := this.1 i
    omega
  · have := (Finset.mem_filter.1 he).2
    have h1 := (YMFlow.Lib.LatticeSym.pdist_le_iff_CondExp _ _ _).1 this i
    simpa [CoordAbs.cabs] using h1

theorem proj_injOn {L : ℕ+} {h : ℕ} (hL : 2 * h < (L : ℕ)) :
    Set.InjOn (proj L) {x | ∃ e ∈ Y0 h, x = e.1 ∨ x = e.tgt} := by
  intro x hx x' hx' hxx
  funext i
  have h1 : ((x i : ℤ) : Torus L) = ((x' i : ℤ) : Torus L) := congrFun hxx i
  have h2 : ((L : ℕ) : ℤ) ∣ x i - x' i :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1.symm
  have a1 := endpoint_coord_le hx i
  have a2 := endpoint_coord_le hx' i
  have : x i - x' i = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd h2 ?_
    rw [abs_lt]
    omega
  linarith

/-- `projLink` is injective on the links of `Y_0`. -/
theorem projLink_inj {L : ℕ+} {h : ℕ} (hL : 2 * h < (L : ℕ)) {e e' : Link ℤ} (he : e ∈ Y0 h)
    (he' : e' ∈ Y0 h) (hee : projLink L e = projLink L e') : e = e' := by
  have h1 : proj L e.1 = proj L e'.1 := by simpa [projLink] using congrArg Prod.fst hee
  have h2 : e.2 = e'.2 := by simpa [projLink] using congrArg Prod.snd hee
  exact Prod.ext (proj_injOn hL ⟨e, he, Or.inl rfl⟩ ⟨e', he', Or.inl rfl⟩ h1) h2

/-- The field equal to `u` on the projections of the links of `Y` and `1` elsewhere. -/
def iota (Y : Finset (Link ℤ)) (L : ℕ+) (u : ↥Y → SU N) : Field (Torus L) (SU N) :=
  fun f => by
    classical
    exact if hf : ∃ e : ↥Y, projLink L e.1 = f then u hf.choose else 1

theorem measurable_iota (Y : Finset (Link ℤ)) (L : ℕ+) :
    Measurable (iota Y L : (↥Y → SU N) → Field (Torus L) (SU N)) := by
  classical
  refine measurable_pi_lambda _ fun f => ?_
  by_cases hf : ∃ e : ↥Y, projLink L e.1 = f
  · simp only [iota, hf, dite_true]
    exact measurable_pi_apply _
  · simp only [iota, hf, dite_false]
    exact measurable_const

theorem iota_apply {Y : Finset (Link ℤ)} {L : ℕ+} (hinj : ∀ e e' : ↥Y, projLink L e.1 = projLink L e'.1 → e = e')
    (u : ↥Y → SU N) (e : ↥Y) : iota Y L u (projLink L e.1) = u e := by
  classical
  have hf : ∃ e' : ↥Y, projLink L e'.1 = projLink L e.1 := ⟨e, rfl⟩
  simp only [iota, hf, dite_true]
  rw [hinj _ _ hf.choose_spec]

/-- Every link of `Λ` based within distance `r < h` of the origin is the projection of a link of `Y_0`. -/
theorem exists_link_of_ball {L : ℕ+} {h r : ℕ} (hr : r + 1 ≤ h) (f : Link (Torus L))
    (hf : pdist f.1 (0 : Pt (Torus L)) ≤ r) : ∃ e ∈ Y0 h, projLink L e = f := by
  have hc : ∀ α, ((f.1 α).valMinAbs).natAbs ≤ r := fun α => by
    have := (YMFlow.Lib.LatticeSym.pdist_le_iff_CondExp _ _ _).1 hf α
    simpa [CoordAbs.cabs] using this
  refine ⟨((fun α => (f.1 α).valMinAbs), f.2), ?_, ?_⟩
  · refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · simp only [ballLinks, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc,
        Finset.mem_univ, and_true]
      intro α
      have := hc α
      omega
    · rw [YMFlow.Lib.LatticeSym.pdist_le_iff_CondExp]
      intro α
      have := hc α
      simp only [Link.tgt, unit, Pi.add_apply, Pi.zero_apply, sub_zero, Pi.single_apply]
      change (( f.1 α).valMinAbs + (if α = f.2 then 1 else 0)).natAbs ≤ h
      split_ifs <;> omega
  · refine Prod.ext (funext fun α => ?_) rfl
    exact ZMod.coe_valMinAbs (f.1 α)

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open YMFlow.CondExp (Y0)
open YMFlow.InfVol (restr gaugeY GaugeInvY)
variable {N : ℕ}
variable {L : ℕ+} {h r : ℕ}

theorem iota_restr_agree (hL : 2 * h < (L : ℕ)) (hr : r + 1 ≤ h) (U : Field (Torus L) (SU N))
    (f : Link (Torus L)) (hf : pdist f.1 (0 : Pt (Torus L)) ≤ r) :
    iota (Y0 h) L (restr (Y0 h) (periodic L U)) f = U f := by
  obtain ⟨e, he, rfl⟩ := exists_link_of_ball hr f hf
  rw [iota_apply (fun a b hab => Subtype.ext (projLink_inj hL a.2 b.2 hab)) _ ⟨e, he⟩]
  rfl

theorem H_gauge (Φ : Field (Torus L) (SU N) → ℝ) (hL : 2 * h < (L : ℕ)) (hr : r + 1 ≤ h)
    (hloc : ∀ U U' : Field (Torus L) (SU N),
      (∀ f : Link (Torus L), pdist f.1 (0 : Pt (Torus L)) ≤ r → U f = U' f) → Φ U = Φ U')
    (hg : ∀ (g : Gauge (Torus L) N) U, Φ (gaugeAct g U) = Φ U) :
    GaugeInvY (Y0 h) fun u => Φ (iota (Y0 h) L u) := by
  classical
  intro g u
  have hinj : ∀ a b : ↥(Y0 h), projLink L a.1 = projLink L b.1 → a = b :=
    fun a b hab => Subtype.ext (projLink_inj hL a.2 b.2 hab)
  let E : Set (Pt ℤ) := {x | ∃ e ∈ Y0 h, x = e.1 ∨ x = e.tgt}
  let gL : Gauge (Torus L) N := fun z => if hz : ∃ x, x ∈ E ∧ proj L x = z then g hz.choose else 1
  have hA : ∀ x ∈ E, gL (proj L x) = g x := by
    intro x hx
    have hz : ∃ x', x' ∈ E ∧ proj L x' = proj L x := ⟨x, hx, rfl⟩
    simp only [gL, hz, dite_true]
    rw [proj_injOn hL hz.choose_spec.1 hx hz.choose_spec.2]
  show Φ (iota (Y0 h) L (gaugeY (Y0 h) g u)) = Φ (iota (Y0 h) L u)
  have key : ∀ f : Link (Torus L), pdist f.1 (0 : Pt (Torus L)) ≤ r →
      iota (Y0 h) L (gaugeY (Y0 h) g u) f = gaugeAct gL (iota (Y0 h) L u) f := by
    intro f hf
    obtain ⟨e, he, rfl⟩ := exists_link_of_ball hr f hf
    rw [iota_apply hinj _ ⟨e, he⟩]
    simp only [gaugeAct, gaugeY, YMFlow.Lib.Misc.projLink_tgt, iota_apply hinj u ⟨e, he⟩]
    change g e.1 * u ⟨e, he⟩ * (g e.tgt)⁻¹ = gL (proj L e.1) * u ⟨e, he⟩ * (gL (proj L e.tgt))⁻¹
    rw [hA e.1 ⟨e, he, Or.inl rfl⟩, hA e.tgt ⟨e, he, Or.inr rfl⟩]
  rw [hloc _ _ key, hg]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem measurable_gaugeAct {R : Type} [CommRing R] (g : Gauge R N) :
    Measurable (gaugeAct g : Field R (SU N) → Field R (SU N)) :=
  measurable_pi_lambda _ fun e =>
    (measurable_const.mul (measurable_pi_apply e)).mul measurable_const

theorem kernelFrom0_zero (F : Flow K) (h : F.Def 0) (U : Field (Torus (F.side 0)) (SU N)) :
    F.kernelFrom0 0 h U = Measure.dirac U := rfl

theorem kernelFrom0_succ (F : Flow K) (m : ℕ) (h : F.Def (m + 1))
    (U : Field (Torus (F.side 0)) (SU N)) :
    F.kernelFrom0 (m + 1) h U = (F.kernelFrom0 m h.prev U).bind (F.stepKernel m h) := rfl

theorem pull_of_trans {R : Type} [CommRing R] {G : Type} [Group G] (Θ : Sym R) (h1 : Θ.perm = 1)
    (h2 : ∀ k, Θ.flip k = false) (U : Link R → G) : Θ.pull U = translate Θ.shift U := by
  funext e
  have hap : Θ.apply e.1 = e.1 + Θ.shift := by
    funext k
    simp [Sym.apply, Sym.sgn, h1, h2]
    rfl
  simp [Sym.pull, Sym.applyLink, h1, h2, translate, hap]

theorem symLift0_trans (F : Flow K) :
    ∀ (m : ℕ) (hm : F.Def m) (Θ : Sym (Torus (F.side m))) (r : Dir → ℕ),
      Θ.perm = 1 → (∀ k, Θ.flip k = false) → (∀ α, r α < (F.side m : ℕ)) →
      (∀ α, Θ.shift α = ((r α : ℕ) : Torus (F.side m))) →
      (F.symLift0 m hm Θ).perm = 1 ∧ (∀ k, (F.symLift0 m hm Θ).flip k = false) ∧
        ∀ α, (F.symLift0 m hm Θ).shift α = ((K.b ^ m * r α : ℕ) : Torus (F.side 0))
  | 0, _, Θ, r, h1, h2, _, h4 => ⟨h1, h2, fun α => by simpa [Flow.symLift0] using h4 α⟩
  | m + 1, hm, Θ, r, h1, h2, h3, h4 => by
      have hs := F.side_succ hm
      have key := symLift0_trans F m hm.prev (Θ.lift hs) (fun α => K.b * r α) h1 h2
        (fun α => by
          rw [hs]
          exact Nat.mul_lt_mul_of_pos_left (h3 α) K.b_pos)
        (fun α => by
          simp only [Sym.lift, coarsePt, h4 α]
          rw [ZMod.val_natCast_of_lt (h3 α)])
      refine ⟨key.1, key.2.1, fun α => ?_⟩
      have := key.2.2 α
      rw [show F.symLift0 (m + 1) hm Θ = F.symLift0 m hm.prev (Θ.lift hs) from rfl, this]
      congr 1
      rw [pow_succ, Nat.mul_assoc]

/-- The centre `ℓ_M j e_4` of `Λ_0`. -/
def centre (F : Flow K) (M j : ℕ) : Pt (Torus (F.side 0)) :=
  fun α => ((K.b ^ M * (if α = 3 then j else 0) : ℕ) : Torus (F.side 0))

/-- The radius `(R_0+2)(ℓ_1+⋯+ℓ_M) + ℓ_M`. -/
def rad (K : Construction N ε) (M : ℕ) : ℕ :=
  (K.R₀ + 2) * ∑ i ∈ Finset.Icc 1 M, K.b ^ i + K.b ^ M

/-- The closed ball of `Λ_0`. -/
def ball {L : ℕ+} (c : Pt (Torus L)) (r : ℕ) : Set (Pt (Torus L)) := {z | pdist z c ≤ r}

theorem attach_near (F : Flow K) (M j : ℕ) (hj : j + 1 < (F.side M : ℕ)) (q : Pt ℤ)
    (hq : ∀ α : Dir, ∃ τ : ℕ, τ ≤ 1 ∧ q α = (((if α = 3 then j else 0) + τ : ℕ) : ℤ)) :
    pdist (F.attachPt M (proj (F.side M) q)) (centre F M j) ≤ K.b ^ M := by
  rw [YMFlow.Lib.LatticeSym.pdist_le_iff_CondExp]
  intro α
  obtain ⟨τ, hτ, hqα⟩ := hq α
  have hval : ((proj (F.side M) q) α).val = (if α = 3 then j else 0) + τ := by
    have h1 : (proj (F.side M) q) α = (((if α = 3 then j else 0) + τ : ℕ) : Torus (F.side M)) := by
      simp only [proj, hqα, Int.cast_natCast]
    rw [h1, ZMod.val_natCast_of_lt]
    split_ifs <;> omega
  have e : F.attachPt M (proj (F.side M) q) α - centre F M j α =
      ((K.b ^ M * τ : ℕ) : Torus (F.side 0)) := by
    simp only [Flow.attachPt, centre, hval]
    push_cast
    ring
  rw [e]
  refine (YMFlow.Lib.Torus.cabs_torus_natCast _).trans ?_
  calc K.b ^ M * τ ≤ K.b ^ M * 1 := Nat.mul_le_mul_left _ hτ
    _ = K.b ^ M := mul_one _

theorem ball_attach_subset (F : Flow K) (M j : ℕ) (hj : j + 1 < (F.side M : ℕ)) (q : Pt ℤ)
    (hq : ∀ α : Dir, ∃ τ : ℕ, τ ≤ 1 ∧ q α = (((if α = 3 then j else 0) + τ : ℕ) : ℤ)) :
    ball (F.attachPt M (proj (F.side M) q))
        ((K.R₀ + 2) * ∑ i ∈ Finset.Icc 1 M, K.b ^ i) ⊆ ball (centre F M j) (rad K M) := by
  intro z hz
  change pdist z (centre F M j) ≤ _
  exact (YMFlow.Lib.LatticeSym.pdist_triangle_Realise z (F.attachPt M (proj (F.side M) q)) (centre F M j)).trans
    (Nat.add_le_add hz (attach_near F M j hj q hq))

/-- `plaqFn j` of the periodic extension is a function of four links. -/
theorem plaqFn_periodic_congr (L : ℕ+) (j : ℕ) {V V' : Field (Torus L) (SU N)}
    (h : ∀ k : Fin 4, V (projLink L ((plaqJ j).links k)) = V' (projLink L ((plaqJ j).links k))) :
    plaqFn j (periodic L V) = plaqFn j (periodic L V') := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Plaq.links] at h0 h1 h2 h3
  simp only [plaqFn, hol, periodic, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at *
  unfold Plaq.links at *
  simp_all [plaqJ, plane12]

theorem links_base (j : ℕ) (k : Fin 4) (α : Dir) :
    ∃ τ : ℕ, τ ≤ 1 ∧ ((plaqJ j).links k).1 α = (((if α = 3 then j else 0) + τ : ℕ) : ℤ) := by
  fin_cases k
  · refine ⟨0, by omega, ?_⟩
    by_cases hα : α = 3 <;> simp [Plaq.links, plaqJ, unit, hα]
  · by_cases hα : α = 0
    · refine ⟨1, le_rfl, ?_⟩
      subst hα
      simp [Plaq.links, plaqJ, plane12, unit]
    · refine ⟨0, by omega, ?_⟩
      simp [Plaq.links, plaqJ, plane12, unit, Pi.single_apply, hα]
  · by_cases hα : α = 1
    · refine ⟨1, le_rfl, ?_⟩
      subst hα
      simp [Plaq.links, plaqJ, plane12, unit]
    · refine ⟨0, by omega, ?_⟩
      simp [Plaq.links, plaqJ, plane12, unit, Pi.single_apply, hα]
  · refine ⟨0, by omega, ?_⟩
    by_cases hα : α = 3 <;> simp [Plaq.links, plaqJ, unit, hα]

/-- Statement 5.1(i) applied to the plaquette `p + j e_4`: `F_j(U_M)` depends only on the variables
attached to the ball of radius `rad` around `ℓ_M j e_4`. -/
theorem plaq_local (hL : Realise.LocalStmt K) (F : Flow K) (M : ℕ) (hM : F.Def M) (j : ℕ)
    (hj : j + 1 < (F.side M : ℕ)) (x x' : F.chainSpace M)
    (h : F.chainAgree (ball (centre F M j) (rad K M)) M x x') :
    plaqFn j (periodic (F.side M) (F.chainU M hM x)) =
      plaqFn j (periodic (F.side M) (F.chainU M hM x')) := by
  refine plaqFn_periodic_congr _ j fun k => ?_
  refine hL.2 F M hM _ x x' ?_
  exact YMFlow.Lib.Misc.chainAgree_mono F (ball_attach_subset F M j hj _ (links_base j k)) M x x' h

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory ProbabilityTheory
open YMFlow.CondExp (Fbar hgt Y0 y4)
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `F̄_j(U)` depends only on the links of `U` based in the ball around `ℓ_M j e_4`. -/
theorem Fbar_congr (hL : Realise.LocalStmt K) (F : Flow K) (M : ℕ) (hM : F.Def M)
    (hG : Joint.Given F M hM) (j : ℕ) (hj : j + 1 < (F.side M : ℕ))
    (U U' : Field (Torus (F.side 0)) (SU N))
    (h : ∀ f : Link (Torus (F.side 0)), f.1 ∈ ball (centre F M j) (rad K M) → U f = U' f) :
    Fbar F M hM j U = Fbar F M hM j U' := by
  rw [Fbar_eq F M hM hG, Fbar_eq F M hM hG]
  exact chainFrom_integral_congr F _ M _ (isBounded_plaq F M hM j)
    (fun x x' hx => plaq_local hL F M hM j hj x x' hx) U U' h

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory ProbabilityTheory

/-- The integral of an integrable function against `μ.bind κ` is the iterated integral. -/
theorem integral_bind_eq {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    [IsProbabilityMeasure μ] (κ : α → Measure β) (hκ : Measurable κ)
    [∀ a, IsProbabilityMeasure (κ a)] (φ : β → ℝ) (hφ : Integrable φ (μ.bind κ)) :
    ∫ y, φ y ∂(μ.bind κ) = ∫ a, ∫ y, φ y ∂κ a ∂μ := by
  let η : Kernel α β := ⟨κ, hκ⟩
  haveI : IsMarkovKernel η := ⟨fun a => by simpa [η] using ‹∀ a, IsProbabilityMeasure (κ a)› a⟩
  have h := Kernel.integral_comp (η := η) (κ := Kernel.const Unit μ) (a := ()) (f := φ)
    (by simpa [Kernel.comp_apply, η] using hφ)
  simpa [Kernel.comp_apply, η] using h

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory ProbabilityTheory
open YMFlow.CondExp (Fbar hgt Y0 y4)
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The product law is the mixture of the laws given `U_0` over Wilson's law. -/
theorem mix_integral (F : Flow K) (M : ℕ) (hM : F.Def M) (hG : Joint.Given F M hM)
    (φ : F.chainSpace M → ℝ) (hφ : IsBoundedBorel φ) :
    ∫ x, φ x ∂F.chainLaw M hM =
      ∫ U, ∫ x, φ x ∂F.chainFrom M U ∂wilsonLaw (F.side 0) (F.βs 0) := by
  haveI := isProbabilityMeasure_wilsonLaw N (F.side 0) (F.βs 0)
  haveI := Flow.isProbabilityMeasure_chainLaw F M hM
  have hb : F.chainLaw M hM = (wilsonLaw (F.side 0) (F.βs 0)).bind (F.chainFrom M) := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.bind_apply hs hG.2.2.2.2.1.aemeasurable]
    have := hG.2.2.1 (s.indicator 1) (measurable_one.indicator hs)
    simpa [lintegral_indicator_one hs] using this
  have hint : Integrable φ ((wilsonLaw (F.side 0) (F.βs 0)).bind (F.chainFrom M)) := by
    rw [← hb]
    exact integrable_of_bdd _ hφ
  rw [hb]
  exact integral_bind_eq _ _ hG.2.2.2.2.1 φ hint

/-- `E_M[Ψ] = E_ν[∫ Ψ(U_M(x)) dP_U(x)]` for a bounded Borel function of `per U_M`. -/
theorem expM_integral (F : Flow K) (M : ℕ) (hM : F.Def M) (hJ : (F.chainLaw M hM).map (F.chainU M hM) = F.law M hM)
    (hG : Joint.Given F M hM) (Ψ : Field ℤ (SU N) → ℝ)
    (hΨ : IsBoundedBorel fun x : F.chainSpace M => Ψ (periodic (F.side M) (F.chainU M hM x)))
    (hΨm : Measurable fun V : Field (Torus (F.side M)) (SU N) => Ψ (periodic (F.side M) V)) :
    expM F M hM Ψ = ∫ U, ∫ x, Ψ (periodic (F.side M) (F.chainU M hM x)) ∂F.chainFrom M U
      ∂wilsonLaw (F.side 0) (F.βs 0) := by
  unfold expM
  rw [← hJ, integral_map (Flow.measurable_chainU F M hM).aemeasurable hΨm.aestronglyMeasurable]
  exact mix_integral F M hM hG _ hΨ

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory ProbabilityTheory

/-- Two ways of pushing a mixture forward: if `κ (f a) = (κ a).map f'`, then
`((μ.map f).bind κ) = (μ.bind κ).map f'`. -/
theorem bind_map_eq {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (κ : α → Measure β) (hκ : Measurable κ) (f : α → α) (f' : β → β) (hf : Measurable f)
    (hf' : Measurable f') (h : ∀ a, κ (f a) = (κ a).map f') :
    (μ.map f).bind κ = (μ.bind κ).map f' := by
  refine Measure.ext fun s hs => ?_
  have hm : Measurable fun a => κ a s := (Measure.measurable_coe hs).comp hκ
  rw [Measure.bind_apply hs hκ.aemeasurable, Measure.map_apply hf' hs,
    Measure.bind_apply (hf' hs) hκ.aemeasurable, lintegral_map hm hf]
  refine lintegral_congr fun a => ?_
  rw [h a, Measure.map_apply hf' hs]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem kernelFrom0_gauge (hA : Hinv.PartA N ε K) (F : Flow K) :
    ∀ (m : ℕ) (hm : F.Def m) (g : Gauge (Torus (F.side 0)) N),
      ∃ g' : Gauge (Torus (F.side m)) N, ∀ U,
        F.kernelFrom0 m hm (gaugeAct g U) = (F.kernelFrom0 m hm U).map (gaugeAct g')
  | 0, hm, g => ⟨g, fun U => by
      rw [kernelFrom0_zero, kernelFrom0_zero]
      rw [Measure.map_dirac' (measurable_gaugeAct g)]⟩
  | m + 1, hm, g => by
      obtain ⟨g', hg'⟩ := kernelFrom0_gauge hA F m hm.prev g
      refine ⟨fun y => g' (coarsePt (F.side_succ hm) y), fun U => ?_⟩
      rw [kernelFrom0_succ, kernelFrom0_succ, hg' U]
      exact bind_map_eq _ _ (Flow.measurable_stepKernel F m hm) _ _ (measurable_gaugeAct g')
        (measurable_gaugeAct _) (fun V => hA F m hm g' V)

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory ProbabilityTheory
open YMFlow.CondExp (Fbar hgt Y0 y4)
open YMFlow.InfVol (restr GaugeInvY)
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}
variable {F : Flow K} {M : ℕ} {hM : F.Def M} {R h : ℕ}

theorem measurable_pull_of_trans {R' : Type} [CommRing R'] (Θ : Sym R') (h1 : Θ.perm = 1)
    (h2 : ∀ k, Θ.flip k = false) :
    Measurable fun V : Field R' (SU N) => Θ.pull V := by
  have : (fun V : Field R' (SU N) => Θ.pull V) = fun V => translate Θ.shift V :=
    funext fun V => pull_of_trans Θ h1 h2 V
  rw [this]
  exact measurable_pi_lambda _ fun e => measurable_pi_apply _

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory ProbabilityTheory

/-- Two Borel functions of a product of probability spaces, the first depending only on
the coordinates in `A`, the second only on those in `B`, `A ∩ B = ∅`, are uncorrelated. -/
theorem pi_integral_mul {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, MeasurableSpace (X i)]
    [∀ i, Nonempty (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (A B : Set ι) (hAB : Disjoint A B) (f g : (∀ i, X i) → ℝ) (hf : Measurable f)
    (hg : Measurable g) (hfA : ∀ x x', (∀ i ∈ A, x i = x' i) → f x = f x')
    (hgB : ∀ x x', (∀ i ∈ B, x i = x' i) → g x = g x') :
    ∫ x, f x * g x ∂(Measure.pi μ) = (∫ x, f x ∂(Measure.pi μ)) * ∫ x, g x ∂(Measure.pi μ) := by
  classical
  let SA : Finset ι := Finset.univ.filter (· ∈ A)
  let SB : Finset ι := Finset.univ.filter (· ∈ B)
  have hS : Disjoint SA SB := by
    rw [Finset.disjoint_filter]
    intro i _ hiA hiB
    exact Set.disjoint_left.mp hAB hiA hiB
  have hI : iIndepFun (fun i (ω : ∀ i, X i) => ω i) (Measure.pi μ) := by
    have := iIndepFun_pi (μ := μ) (X := fun i => (id : X i → X i))
      (fun i => aemeasurable_id)
    exact this
  have hind := hI.indepFun_finset SA SB hS (fun i => measurable_pi_apply i)
  let d : ∀ i, X i := fun i => Classical.arbitrary (X i)
  let ext : ∀ T : Finset ι, (∀ i : T, X i) → ∀ i, X i :=
    fun T v i => if h : i ∈ T then v ⟨i, h⟩ else d i
  have hext : ∀ T : Finset ι, Measurable (ext T) := by
    intro T
    refine measurable_pi_lambda _ fun i => ?_
    by_cases h : i ∈ T
    · simp only [ext, h, dite_true]
      exact measurable_pi_apply _
    · simp only [ext, h, dite_false]
      exact measurable_const
  have e1 : f = (f ∘ ext SA) ∘ fun (ω : ∀ i, X i) (i : SA) => ω i := by
    funext x
    refine hfA _ _ fun i hi => ?_
    have : i ∈ SA := by simp [SA, hi]
    simp [ext, this]
  have e2 : g = (g ∘ ext SB) ∘ fun (ω : ∀ i, X i) (i : SB) => ω i := by
    funext x
    refine hgB _ _ fun i hi => ?_
    have : i ∈ SB := by simp [SB, hi]
    simp [ext, this]
  have hind' : IndepFun f g (Measure.pi μ) := by
    rw [e1, e2]
    exact hind.comp (hf.comp (hext SA)) (hg.comp (hext SB))
  exact hind'.integral_mul_eq_mul_integral hf.aestronglyMeasurable hg.aestronglyMeasurable

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory ProbabilityTheory
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- One level: functions of `(ζ, ω)` attached to disjoint sets of links and of sites are uncorrelated. -/
theorem level_integral_mul {L : ℕ+} (γ : ℝ) (A B : Set (Link (Torus L)))
    (A' B' : Set (Site L)) (hAB : Disjoint A B) (hAB' : Disjoint A' B')
    (f g : Field (Torus L) (SU N) × Ω L → ℝ) (hf : IsBoundedBorel f) (hg : IsBoundedBorel g)
    (hfA : ∀ p p' : Field (Torus L) (SU N) × Ω L, (∀ e ∈ A, p.1 e = p'.1 e) →
      (∀ z ∈ A', p.2 z = p'.2 z) → f p = f p')
    (hgB : ∀ p p' : Field (Torus L) (SU N) × Ω L, (∀ e ∈ B, p.1 e = p'.1 e) →
      (∀ z ∈ B', p.2 z = p'.2 z) → g p = g p') :
    ∫ p, f p * g p ∂((noiseField N L γ).prod (omegaLaw L)) =
      (∫ p, f p ∂((noiseField N L γ).prod (omegaLaw L))) *
        ∫ p, g p ∂((noiseField N L γ).prod (omegaLaw L)) := by
  have hprob : IsProbabilityMeasure ((noiseField N L γ).prod (omegaLaw L)) := inferInstance
  have hfg := mulBB hf hg
  rw [integral_prod_symm _ (integrable_of_bdd _ hfg), integral_prod_symm _ (integrable_of_bdd _ hf),
    integral_prod_symm _ (integrable_of_bdd _ hg)]
  have hΦ := isBounded_integral (noiseField N L γ) (f := fun q : Ω L × Field (Torus L) (SU N) =>
    f (q.2, q.1)) ⟨hf.1.comp measurable_swap, hf.2.choose, fun q => hf.2.choose_spec _⟩
  have hΨ := isBounded_integral (noiseField N L γ) (f := fun q : Ω L × Field (Torus L) (SU N) =>
    g (q.2, q.1)) ⟨hg.1.comp measurable_swap, hg.2.choose, fun q => hg.2.choose_spec _⟩
  have step : ∀ ω : Ω L, ∫ ζ, f (ζ, ω) * g (ζ, ω) ∂(noiseField N L γ) =
      (∫ ζ, f (ζ, ω) ∂(noiseField N L γ)) * ∫ ζ, g (ζ, ω) ∂(noiseField N L γ) := by
    intro ω
    exact pi_integral_mul (X := fun _ : Link (Torus L) => SU N) (fun _ => noiseLaw N γ) A B hAB
      (fun ζ => f (ζ, ω)) (fun ζ => g (ζ, ω)) (hf.1.comp measurable_prodMk_right)
      (hg.1.comp measurable_prodMk_right)
      (fun ζ ζ' h => hfA _ _ h fun _ _ => rfl) (fun ζ ζ' h => hgB _ _ h fun _ _ => rfl)
  simp_rw [step]
  exact pi_integral_mul (X := fun _ : Site L => unitInterval) (fun _ => volume) A' B' hAB'
    (fun ω => ∫ ζ, f (ζ, ω) ∂(noiseField N L γ)) (fun ω => ∫ ζ, g (ζ, ω) ∂(noiseField N L γ))
    (by simpa using hΦ.1) (by simpa using hΨ.1)
    (fun ω ω' h => integral_congr_ae (Filter.Eventually.of_forall fun ζ => hfA _ _ (fun _ _ => rfl) h))
    (fun ω ω' h => integral_congr_ae (Filter.Eventually.of_forall fun ζ => hgB _ _ (fun _ _ => rfl) h))

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory ProbabilityTheory
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}
variable (F : Flow K)

/-- Functions attached to disjoint sets of points are uncorrelated under `chainFrom j U`. -/
theorem chainFrom_integral_mul (S₀ S₁ : Set (Pt (Torus (F.side 0)))) (hS : Disjoint S₀ S₁) :
    ∀ (j : ℕ) (f g : F.chainSpace j → ℝ), IsBoundedBorel f → IsBoundedBorel g →
      (∀ x x', F.chainAgree S₀ j x x' → f x = f x') →
      (∀ x x', F.chainAgree S₁ j x x' → g x = g x') →
      ∀ U : Field (Torus (F.side 0)) (SU N),
        ∫ x, f x * g x ∂F.chainFrom j U = (∫ x, f x ∂F.chainFrom j U) * ∫ x, g x ∂F.chainFrom j U
  | 0, f, g, hf, hg, _, _, U => by
      rw [chainFrom_zero_integral F hf, chainFrom_zero_integral F hg,
        chainFrom_zero_integral F (mulBB hf hg)]
  | j + 1, f, g, hf, hg, hfS, hgS, U => by
      change ∫ x, f x * g x ∂((F.chainFrom j U).prod ((noiseField N (F.side (j + 1)) (F.βs j)).prod
        (omegaLaw (F.side (j + 1))))) =
        (∫ x, f x ∂((F.chainFrom j U).prod ((noiseField N (F.side (j + 1)) (F.βs j)).prod
          (omegaLaw (F.side (j + 1)))))) * ∫ x, g x ∂((F.chainFrom j U).prod
            ((noiseField N (F.side (j + 1)) (F.βs j)).prod (omegaLaw (F.side (j + 1)))))
      have hfg := mulBB hf hg
      rw [integral_prod _ (integrable_of_bdd _ hfg), integral_prod _ (integrable_of_bdd _ hf),
        integral_prod _ (integrable_of_bdd _ hg)]
      have hF := isBounded_integral ((noiseField N (F.side (j + 1)) (F.βs j)).prod
        (omegaLaw (F.side (j + 1)))) hf
      have hG := isBounded_integral ((noiseField N (F.side (j + 1)) (F.βs j)).prod
        (omegaLaw (F.side (j + 1)))) hg
      have step : ∀ x, ∫ w, f (x, w) * g (x, w) ∂((noiseField N (F.side (j + 1)) (F.βs j)).prod
          (omegaLaw (F.side (j + 1)))) =
          (∫ w, f (x, w) ∂((noiseField N (F.side (j + 1)) (F.βs j)).prod
            (omegaLaw (F.side (j + 1))))) * ∫ w, g (x, w) ∂((noiseField N (F.side (j + 1))
              (F.βs j)).prod (omegaLaw (F.side (j + 1)))) := by
        intro x
        refine level_integral_mul (F.βs j)
          {e | F.attachPt (j + 1) e.1 ∈ S₀} {e | F.attachPt (j + 1) e.1 ∈ S₁}
          {z | F.attachPt (j + 1) z.base ∈ S₀} {z | F.attachPt (j + 1) z.base ∈ S₁}
          ?_ ?_ (fun w => f (x, w)) (fun w => g (x, w))
          ⟨hf.1.comp measurable_prodMk_left, hf.2.choose, fun w => hf.2.choose_spec _⟩
          ⟨hg.1.comp measurable_prodMk_left, hg.2.choose, fun w => hg.2.choose_spec _⟩
          (fun p p' h1 h2 => hfS _ _ ⟨chainAgree_refl F S₀ j x, h1, h2⟩)
          (fun p p' h1 h2 => hgS _ _ ⟨chainAgree_refl F S₁ j x, h1, h2⟩)
        · rw [Set.disjoint_left]
          intro e he he'
          exact Set.disjoint_left.mp hS he he'
        · rw [Set.disjoint_left]
          intro e he he'
          exact Set.disjoint_left.mp hS he he'
      simp_rw [step]
      exact chainFrom_integral_mul S₀ S₁ hS j _ _ hF hG
        (fun x x' h => integral_congr_ae (Filter.Eventually.of_forall fun w =>
          hfS _ _ ⟨h, fun _ _ => rfl, fun _ _ => rfl⟩))
        (fun x x' h => integral_congr_ae (Filter.Eventually.of_forall fun w =>
          hgS _ _ ⟨h, fun _ _ => rfl, fun _ _ => rfl⟩)) U

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory ProbabilityTheory
open YMFlow.CondExp (Fbar hgt Y0 y4)
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- Independence of `F_0(U_M)` and `F_R(U_M)` given `U_0`: `E[F_0 F_R | U_0] = F̄_0 F̄_R`. -/
theorem Fbar_mul (hL : Realise.LocalStmt K) (F : Flow K) (M : ℕ) (hM : F.Def M)
    (hG : Joint.Given F M hM) (j j' : ℕ) (hj : j + 1 < (F.side M : ℕ)) (hj' : j' + 1 < (F.side M : ℕ))
    (hd : Disjoint (ball (centre F M j) (rad K M)) (ball (centre F M j') (rad K M)))
    (U : Field (Torus (F.side 0)) (SU N)) :
    ∫ x, plaqFn j (periodic (F.side M) (F.chainU M hM x)) *
        plaqFn j' (periodic (F.side M) (F.chainU M hM x)) ∂F.chainFrom M U =
      Fbar F M hM j U * Fbar F M hM j' U := by
  rw [Fbar_eq F M hM hG, Fbar_eq F M hM hG]
  exact chainFrom_integral_mul F _ _ hd M _ _ (isBounded_plaq F M hM j) (isBounded_plaq F M hM j')
    (fun x x' hx => plaq_local hL F M hM j hj x x' hx)
    (fun x x' hx => plaq_local hL F M hM j' hj' x x' hx) U

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The facts used, with the numerical consequences of the hypotheses of Statement 9.1 already drawn:
`ℓ = b^M`, `4h = Rℓ`, `6 R_0 + 24 ≤ R`, `2R < L/ℓ`, `L = ℓ · (L/ℓ)`. -/
structure Setup (F : Flow K) (M : ℕ) (hM : F.Def M) (R h : ℕ) : Prop where
  hL : Realise.LocalStmt K
  hS : Realise.SymStmt K
  hA : Hinv.PartA N ε K
  hG : Joint.Given F M hM
  hJ : (F.chainLaw M hM).map (F.chainU M hM) = F.law M hM
  hR4 : 4 * h = R * K.b ^ M
  hR : 6 * K.R₀ + 24 ≤ R
  hsM : 2 * R < (F.side M : ℕ)
  hs0 : (F.side 0 : ℕ) = K.b ^ M * F.side M

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory ProbabilityTheory
open YMFlow.CondExp (Fbar hgt Y0 y4)
open YMFlow.InfVol (restr GaugeInvY)
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}
variable {F : Flow K} {M : ℕ} {hM : F.Def M} {R h : ℕ}

/-- Part (b): `F̄_R(U) = F̄_0(θ_{4y} U)`, from Statement 5.1(ii). -/
theorem part_b (S : Setup F M hM R h) (U : Field (Torus (F.side 0)) (SU N)) :
    Fbar F M hM R U = Fbar F M hM 0 (translate (proj (F.side 0) (y4 h)) U) := by
  let Θ : Sym (Torus (F.side M)) := ⟨1, fun _ => false, proj (F.side M) ((R : ℤ) • unit (3 : Dir))⟩
  let r : Dir → ℕ := fun α => if α = 3 then R else 0
  have hsh : ∀ α, Θ.shift α = ((r α : ℕ) : Torus (F.side M)) := by
    intro α
    by_cases hα : α = 3 <;> simp [Θ, r, proj, unit, hα]
  have hr : ∀ α, r α < (F.side M : ℕ) := by
    intro α
    have := S.hsM
    have := S.hR
    by_cases hα : α = 3
    · simp only [r, hα, if_true]
      omega
    · simp only [r, hα, if_false]
      omega
  obtain ⟨h1, h2, h3⟩ := symLift0_trans F M hM Θ r rfl (fun _ => rfl) hr hsh
  have hΘ0 : (F.symLift0 M hM Θ).pull U = translate (proj (F.side 0) (y4 h)) U := by
    rw [pull_of_trans _ h1 h2]
    congr 1
    funext α
    rw [h3 α]
    by_cases hα : α = 3
    · simp only [r, hα, if_true, proj, y4, Pi.single_eq_same]
      push_cast
      have h4 := congrArg (fun n : ℕ => (n : Torus (F.side 0))) S.hR4
      push_cast at h4
      rw [h4]
      ring
    · simp [r, hα, proj, y4]
  have hpull : Measurable fun V : Field (Torus (F.side M)) (SU N) => Θ.pull V :=
    measurable_pull_of_trans Θ rfl (fun _ => rfl)
  have hpt : ∀ V : Field (Torus (F.side M)) (SU N),
      plaqFn R (periodic (F.side M) V) = plaqFn 0 (periodic (F.side M) (Θ.pull V)) := by
    intro V
    rw [pull_of_trans Θ rfl (fun _ => rfl), plaqFn_translate, ← YMFlow.Lib.Torus.periodic_translate]
  unfold Fbar
  calc ∫ V, plaqFn R (periodic (F.side M) V) ∂F.kernelFrom0 M hM U
      = ∫ V, plaqFn 0 (periodic (F.side M) (Θ.pull V)) ∂F.kernelFrom0 M hM U :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = ∫ W, plaqFn 0 (periodic (F.side M) W) ∂(F.kernelFrom0 M hM U).map fun V => Θ.pull V :=
        (integral_map hpull.aemeasurable
          (measurable_plaqFn_periodic (F.side M) 0).aestronglyMeasurable).symm
    _ = ∫ W, plaqFn 0 (periodic (F.side M) W)
          ∂F.kernelFrom0 M hM ((F.symLift0 M hM Θ).pull U) := by rw [S.hS F M hM Θ U]
    _ = _ := by rw [hΘ0]

theorem Fbar_gauge (S : Setup F M hM R h) (j : ℕ) (g : Gauge (Torus (F.side 0)) N)
    (U : Field (Torus (F.side 0)) (SU N)) :
    Fbar F M hM j (gaugeAct g U) = Fbar F M hM j U := by
  obtain ⟨g', hg'⟩ := kernelFrom0_gauge S.hA F M hM g
  unfold Fbar
  rw [hg' U, integral_map (measurable_gaugeAct g').aemeasurable
    (measurable_plaqFn_periodic (F.side M) j).aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun V => plaqFn_periodic_gauge _ _ _ _)

theorem part_a_R (S : Setup F M hM R h) (H : (↥(Y0 h) → SU N) → ℝ)
    (hH : ∀ U, Fbar F M hM 0 U = H (restr (Y0 h) (periodic (F.side 0) U)))
    (U : Field (Torus (F.side 0)) (SU N)) :
    Fbar F M hM R U = H (restr (Y0 h) (translate (y4 h) (periodic (F.side 0) U))) := by
  rw [part_b S, hH, YMFlow.Lib.Torus.periodic_translate]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar.Setup

open MeasureTheory
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}
variable {F : Flow K} {M : ℕ} {hM : F.Def M} {R h : ℕ}

theorem rad_le (S : Setup F M hM R h) : rad K M + 1 ≤ h ∧ 2 * rad K M < R * K.b ^ M := by
  have hb := S.hL.1 M
  have hl : 1 ≤ K.b ^ M := Nat.one_le_pow _ _ K.b_pos
  have h1 := Nat.mul_le_mul_left (K.R₀ + 2) hb
  have h2 := Nat.mul_le_mul_right (K.b ^ M) S.hR
  have h4 := S.hR4
  unfold rad
  constructor <;> nlinarith

theorem two_h_lt (S : Setup F M hM R h) : 2 * h < (F.side 0 : ℕ) := by
  have hl : 1 ≤ K.b ^ M := Nat.one_le_pow _ _ K.b_pos
  have h1 : R < F.side M := by have := S.hsM; omega
  have h2 : R * K.b ^ M < F.side M * K.b ^ M := Nat.mul_lt_mul_of_pos_right h1 hl
  have h4 := S.hR4
  rw [S.hs0]
  nlinarith

theorem R_lt (S : Setup F M hM R h) : R + 1 < (F.side M : ℕ) := by
  have := S.hR
  have := S.hsM
  omega

theorem one_lt (S : Setup F M hM R h) : 0 + 1 < (F.side M : ℕ) := by
  have := S.hR
  have := S.hsM
  omega

end YMFlow.Lib.Haar.Setup

namespace YMFlow.Lib.Haar

open MeasureTheory
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}
variable {F : Flow K} {M : ℕ} {hM : F.Def M} {R h : ℕ}

theorem centre_zero (F : Flow K) (M : ℕ) : centre F M 0 = 0 := by
  funext α
  simp [centre]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory ProbabilityTheory
open YMFlow.CondExp (Fbar hgt Y0 y4)
open YMFlow.InfVol (restr GaugeInvY)
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}
variable {F : Flow K} {M : ℕ} {hM : F.Def M} {R h : ℕ}

theorem Fbar0_loc (S : Setup F M hM R h) (U U' : Field (Torus (F.side 0)) (SU N))
    (hU : ∀ f : Link (Torus (F.side 0)), pdist f.1 (0 : Pt (Torus (F.side 0))) ≤ rad K M →
      U f = U' f) : Fbar F M hM 0 U = Fbar F M hM 0 U' :=
  Fbar_congr S.hL F M hM S.hG 0 S.one_lt U U' fun f hf => hU f (by
    have : pdist f.1 (centre F M 0) ≤ rad K M := hf
    rwa [centre_zero] at this)

/-- Part (a): `F̄_0` is Borel, `[0,2]`-valued, gauge invariant, and `F̄_0 = H ∘ restr ∘ per`. -/
theorem part_a (S : Setup F M hM R h) :
    Measurable (Fbar F M hM 0) ∧ (∀ U, 0 ≤ Fbar F M hM 0 U ∧ Fbar F M hM 0 U ≤ 2) ∧
    (∀ (g : Gauge (Torus (F.side 0)) N) U, Fbar F M hM 0 (gaugeAct g U) = Fbar F M hM 0 U) ∧
    ∃ H : (↥(Y0 h) → SU N) → ℝ, Measurable H ∧ (∀ u, 0 ≤ H u ∧ H u ≤ 2) ∧ GaugeInvY (Y0 h) H ∧
      ∀ U, Fbar F M hM 0 U = H (restr (Y0 h) (periodic (F.side 0) U)) := by
  refine ⟨measurable_Fbar F M hM 0, Fbar_mem F M hM S.hG 0, fun g U => Fbar_gauge S 0 g U,
    fun u => Fbar F M hM 0 (iota (Y0 h) (F.side 0) u), ?_, fun u => Fbar_mem F M hM S.hG 0 _, ?_, ?_⟩
  · exact (measurable_Fbar F M hM 0).comp (measurable_iota _ _)
  · exact H_gauge (Fbar F M hM 0) S.two_h_lt S.rad_le.1 (Fbar0_loc S) fun g U => Fbar_gauge S 0 g U
  · intro U
    exact Fbar0_loc S _ _ fun f hf => (iota_restr_agree S.two_h_lt S.rad_le.1 U f hf).symm

end YMFlow.Lib.Haar
