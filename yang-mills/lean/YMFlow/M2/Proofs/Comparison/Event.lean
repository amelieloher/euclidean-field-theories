module

public import YMFlow.M2.Statements.OneStep
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.LatticeSym.LatticeSym01

/-!
# p.comparison: the event (Steps 2 and 3 of the proof)

* the cube `Y` of radius `R` around the projection of a point `o'` of `ℤ⁴`: its links are the projections
  of the links of the cube around `o'` in `ℤ⁴`, injectively when `2R < L` (`cubeVal`: a field of `ℤ⁴`
  read on the torus cube);
* `exists_setting`: from a set `E` of fields `U` with a gauge transformation `g` such that
  `|s⁻¹ log(gU)_e - B°_e| < δ` on the links of `Y`, an event setting of (e.event) (M1 `EventSetting`) whose
  event contains `E` and on which the field `B` is within `δ` of `B°`: the gauge transformation is the first
  member of a dense sequence with this property (Step 3 of the proof, 09:398-403).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M2.Proofs.Comparison

variable {N : ℕ}

/-! ## Cubes of `ℤ⁴` and of the torus -/

theorem inCubeT_proj {L : ℕ+} {o' x : Pt ℤ} {R : ℕ} (h : InCube o' R x) :
    InCubeT (proj L o') R (proj L x) := by
  refine ⟨x - o', fun α => h α, ?_⟩
  funext α
  simp [proj]

theorem linkOfCubeT_projLink {L : ℕ+} {o' : Pt ℤ} {R : ℕ} {e : Link ℤ} (h1 : InCube o' R e.1)
    (h2 : InCube o' R e.tgt) : LinkOfCubeT (proj L o') R (projLink L e) := by
  refine ⟨inCubeT_proj h1, ?_⟩
  have : (projLink L e).tgt = proj L e.tgt := by
    simp only [Link.tgt, projLink]
    exact (YMFlow.Lib.LatticeSym.proj_add_unit e.1 e.2).symm
  rw [this]
  exact inCubeT_proj h2

/-- The projection is injective on a cube of side less than `L`. -/
theorem proj_injOn_cube {L : ℕ+} {o' x y : Pt ℤ} {R : ℕ} (hR : 2 * R < (L : ℕ)) (hx : InCube o' R x)
    (hy : InCube o' R y) (h : proj L x = proj L y) : x = y := by
  funext α
  have h1 := congrFun h α
  simp only [proj] at h1
  have hd : ((L : ℕ) : ℤ) ∣ x α - y α := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1.symm
  have hb : |x α - y α| < ((L : ℕ) : ℤ) := by
    have := hx α; have := hy α
    rw [abs_lt]; constructor <;> [skip; skip] <;>
      (rw [abs_le] at *; omega)
  have := Int.eq_zero_of_abs_lt_dvd hd hb
  omega

theorem link_eq_of_proj {L : ℕ+} {o' : Pt ℤ} {R : ℕ} (hR : 2 * R < (L : ℕ)) {e e' : Link ℤ}
    (he : InCube o' R e.1) (he' : InCube o' R e'.1) (h : projLink L e = projLink L e') : e = e' := by
  have h1 : proj L e.1 = proj L e'.1 := by
    have := congrArg Prod.fst h; simpa [projLink] using this
  have h2 : e.2 = e'.2 := by
    have := congrArg Prod.snd h; simpa [projLink] using this
  exact Prod.ext (proj_injOn_cube hR he he' h1) h2

open Classical in
/-- The values of a field `B` of `ℤ⁴` at the links of the cube of radius `R` around `o'`, read at the
projected links of the torus (zero at the other links of the torus). -/
def cubeVal {L : ℕ+} (o' : Pt ℤ) (R : ℕ) (B : Field ℤ (Lie N)) (eT : Link (Torus L)) : Lie N :=
  if h : ∃ e : Link ℤ, (InCube o' R e.1 ∧ InCube o' R e.tgt) ∧ projLink L e = eT then
    B h.choose else 0

theorem cubeVal_projLink {L : ℕ+} {o' : Pt ℤ} {R : ℕ} (hR : 2 * R < (L : ℕ)) (B : Field ℤ (Lie N))
    {e : Link ℤ} (h1 : InCube o' R e.1) (h2 : InCube o' R e.tgt) :
    cubeVal (L := L) o' R B (projLink L e) = B e := by
  have h : ∃ e' : Link ℤ, (InCube o' R e'.1 ∧ InCube o' R e'.tgt) ∧ projLink L e' = projLink L e :=
    ⟨e, ⟨h1, h2⟩, rfl⟩
  unfold cubeVal
  rw [dif_pos h]
  have hs := h.choose_spec
  rw [link_eq_of_proj hR hs.1.1 h1 hs.2]

theorem norm_cubeVal_le {L : ℕ+} (o' : Pt ℤ) (R : ℕ) {B : Field ℤ (Lie N)} {M : ℝ}
    (hB : ∀ e, ‖B e‖ ≤ M) (hM : 0 ≤ M) (eT : Link (Torus L)) : ‖cubeVal o' R B eT‖ ≤ M := by
  unfold cubeVal
  split_ifs
  · exact hB _
  · simpa using hM

/-- The centred cube of radius `R` is the cube with corner `o - R` and side `2R`. -/
theorem inCubeSideT_of_inCubeT {L : ℕ+} {o x : Pt (Torus L)} {R : ℕ} (h : InCubeT o R x) :
    InCubeSideT (o - proj L (fun _ => (R : ℤ))) (2 * R) x := by
  obtain ⟨z, hz, rfl⟩ := h
  refine ⟨fun α => z α + R, fun α => ?_, ?_⟩
  · have := hz α
    rw [abs_le] at this
    constructor <;> push_cast <;> omega
  · funext α
    simp only [proj, Pi.add_apply, Pi.sub_apply]
    push_cast
    ring

theorem linkOfCubeSideT_of_linkOfCubeT {L : ℕ+} {o : Pt (Torus L)} {R : ℕ} {e : Link (Torus L)}
    (h : LinkOfCubeT o R e) : LinkOfCubeSideT (o - proj L (fun _ => (R : ℤ))) (2 * R) e :=
  ⟨inCubeSideT_of_inCubeT h.1, inCubeSideT_of_inCubeT h.2⟩

/-! ## Open sets of gauge transformations and of fields -/

/-- The good values of a link variable: `|W| < c₁` and `|t log W - X| < δ`. -/
def goodSet (c₁ t δ : ℝ) (X : Lie N) : Set (SU N) :=
  {W | absSU W < c₁ ∧ ‖t • logSU W - X‖ < δ}

theorem isOpen_goodSet {c₁ : ℝ} (hc₁ : LogRadius N c₁) (t δ : ℝ) (X : Lie N) :
    IsOpen (goodSet c₁ t δ X) := by
  have hs : IsOpen {W : SU N | absSU W < c₁} :=
    isOpen_lt YMFlow.Lib.Misc.continuous_absSU continuous_const
  have hf : ContinuousOn (fun W : SU N => t • logSU W - X) {W : SU N | absSU W < c₁} :=
    ((YMFlow.Lib.SUChart.continuousOn_logSU hc₁).const_smul t).sub continuousOn_const
  have := hf.isOpen_inter_preimage hs (Metric.isOpen_ball (x := (0 : Lie N)) (ε := δ))
  convert this using 1
  ext W
  simp [goodSet, Metric.mem_ball, dist_zero_right]

/-- The fields whose gauge transform by `g` is good on the links of a cube. -/
def goodFields {L : ℕ+} (c₁ t δ : ℝ) (o : Pt (Torus L)) (R : ℕ) (T : Field (Torus L) (Lie N))
    (g : Gauge (Torus L) N) : Set (Field (Torus L) (SU N)) :=
  {V | ∀ eT, LinkOfCubeT o R eT → gaugeAct g V eT ∈ goodSet c₁ t δ (T eT)}

theorem mem_goodFields_iff {L : ℕ+} {c₁ t δ : ℝ} {o : Pt (Torus L)} {R : ℕ}
    {T : Field (Torus L) (Lie N)} {g : Gauge (Torus L) N} {V : Field (Torus L) (SU N)} :
    V ∈ goodFields c₁ t δ o R T g ↔ ∀ eT, LinkOfCubeT o R eT →
      absSU (gaugeAct g V eT) < c₁ ∧ ‖t • logSU (gaugeAct g V eT) - T eT‖ < δ := Iff.rfl

theorem isOpen_goodFields {L : ℕ+} {c₁ : ℝ} (hc₁ : LogRadius N c₁) (t δ : ℝ) (o : Pt (Torus L))
    (R : ℕ) (T : Field (Torus L) (Lie N)) (g : Gauge (Torus L) N) :
    IsOpen (goodFields c₁ t δ o R T g) := by
  have : goodFields c₁ t δ o R T g =
      ⋂ eT, {V | LinkOfCubeT o R eT → gaugeAct g V eT ∈ goodSet c₁ t δ (T eT)} := by
    ext V; simp [goodFields]
  rw [this]
  refine isOpen_iInter_of_finite fun eT => ?_
  by_cases h : LinkOfCubeT o R eT
  · simp only [h, true_implies]
    exact (isOpen_goodSet hc₁ t δ (T eT)).preimage
      ((continuous_apply eT).comp (YMFlow.Lib.Misc.continuous_gaugeAct g))
  · simp [h]

/-- The gauge transformations which make a field good on the links of a cube form an open set. -/
theorem isOpen_goodGauges {L : ℕ+} {c₁ : ℝ} (hc₁ : LogRadius N c₁) (t δ : ℝ) (o : Pt (Torus L))
    (R : ℕ) (T : Field (Torus L) (Lie N)) (V : Field (Torus L) (SU N)) :
    IsOpen {g : Gauge (Torus L) N | V ∈ goodFields c₁ t δ o R T g} := by
  have : {g : Gauge (Torus L) N | V ∈ goodFields c₁ t δ o R T g} =
      ⋂ eT, {g | LinkOfCubeT o R eT → gaugeAct g V eT ∈ goodSet c₁ t δ (T eT)} := by
    ext g; simp [goodFields]
  rw [this]
  refine isOpen_iInter_of_finite fun eT => ?_
  by_cases h : LinkOfCubeT o R eT
  · simp only [h, true_implies]
    refine (isOpen_goodSet hc₁ t δ (T eT)).preimage ?_
    unfold gaugeAct
    fun_prop
  · simp [h]

/-! ## The event setting -/

section Setting

variable {ε : ℝ} {K : Construction N ε}

open Classical in
/-- An event setting whose event contains `E` and on which `B` is within `δ` of `T` on the cube. -/
theorem exists_setting (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) {c₁ : ℝ} (hc₁ : LogRadius N c₁)
    (χ₀ : ℝ → ℝ) {DE : ℝ} (hDE : 6 ≤ DE) (X₀ : Lie N) (hX₀ : ‖X₀‖ = 1)
    (o : Pt (Torus (F.side (m + 1)))) (R : ℕ) (hR : 0 < R)
    (hlo : Real.log (F.βs m) ^ 6 ≤ 2 * (R : ℝ) + 1) (hhi : 2 * (R : ℝ) + 1 ≤ Real.log (F.βs m) ^ DE)
    (hside : 2 * R + 1 < (F.side (m + 1) : ℕ)) (T : Field (Torus (F.side (m + 1))) (Lie N)) {M δ : ℝ}
    (hT : ∀ e, ‖T e‖ ≤ M) (hMδ : M + δ ≤ Real.log (F.βs m) ^ DE) (hβ : 0 < F.βs m)
    (E : Set (Field (Torus (F.side (m + 1))) (SU N)))
    (hE : ∀ U ∈ E, ∃ g, U ∈ goodFields c₁ (F.βs m ^ ((1 : ℝ) / 2)) δ o R T g)
    (hPE : ENNReal.ofReal (Real.exp (-(Real.log (F.βs m) ^ DE))) ≤ F.law (m + 1) hm1 E) :
    ∃ S : EventSetting F m hm1 c₁ χ₀ DE, S.o = o ∧ S.RY = R ∧
      ∀ V ∈ S.𝒰, ∀ e, LinkOfCubeT o R e → ‖S.Bfld V e - T e‖ < δ := by
  set t := F.βs m ^ ((1 : ℝ) / 2) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hβ _
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (Gauge (Torus (F.side (m + 1))) N)
  set G : ℕ → Set (Field (Torus (F.side (m + 1))) (SU N)) := fun k => goodFields c₁ t δ o R T (u k)
  set 𝒰 := ⋃ k, G k with h𝒰
  have hGo : ∀ k, IsOpen (G k) := fun k => isOpen_goodFields hc₁ t δ o R T (u k)
  have h𝒰o : IsOpen 𝒰 := isOpen_iUnion hGo
  have hp : ∀ V, ∃ k, V ∈ G k ∨ V ∉ 𝒰 := by
    intro V
    by_cases hV : V ∈ 𝒰
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hV
      exact ⟨k, Or.inl hk⟩
    · exact ⟨0, Or.inr hV⟩
  have hpm : ∀ k, MeasurableSet {V | V ∈ G k ∨ V ∉ 𝒰} := fun k =>
    (hGo k).measurableSet.union h𝒰o.measurableSet.compl
  have hE𝒰 : E ⊆ 𝒰 := by
    intro U hU
    obtain ⟨g, hg⟩ := hE U hU
    obtain ⟨k, hk⟩ := hu.exists_mem_open (isOpen_goodGauges hc₁ t δ o R T U) ⟨g, hg⟩
    exact Set.mem_iUnion.2 ⟨k, hk⟩
  have hprob : Real.exp (-(Real.log (F.βs m) ^ DE)) ≤ (F.law (m + 1) hm1 𝒰).toReal := by
    haveI := YMFlow.Lib.Misc.isProbabilityMeasure_law F (m + 1) hm1
    rw [← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact hPE.trans (measure_mono hE𝒰)
  have hgood : ∀ V ∈ 𝒰, V ∈ G (Nat.find (hp V)) := by
    intro V hV
    have := Nat.find_spec (hp V)
    tauto
  refine ⟨⟨hDE, o, R, hR, hlo, hhi, hside, 𝒰, h𝒰o.measurableSet, fun V => u (Nat.find (hp V)),
    measurable_from_nat.comp (measurable_find hp hpm), hprob, ?_, X₀, hX₀⟩, rfl, rfl, ?_⟩
  · intro V hV e he
    obtain ⟨h1, h2⟩ := hgood V hV e he
    refine ⟨h1, ?_⟩
    have hn : ‖t • logSU (gaugeAct (u (Nat.find (hp V))) V e)‖ ≤ Real.log (F.βs m) ^ DE := by
      have := norm_le_insert' (t • logSU (gaugeAct (u (Nat.find (hp V))) V e)) (T e)
      linarith [hT e]
    rw [norm_smul, Real.norm_of_nonneg ht0.le] at hn
    have hinv : F.βs m ^ (-(1 / 2 : ℝ)) = t⁻¹ := by
      rw [ht, Real.rpow_neg hβ.le]
    rw [hinv, ← div_eq_inv_mul, le_div_iff₀ ht0, mul_comm]
    exact hn
  · intro V hV e he
    have hs : (F.βs m ^ (-(1 / 2 : ℝ)))⁻¹ = t := by
      rw [ht, Real.rpow_neg hβ.le, inv_inv]
    simp only [EventSetting.Bfld, EventSetting.s, hs]
    rw [if_pos ⟨hV, he⟩]
    exact (hgood V hV e he).2

end Setting

end YMFlow.M2.Proofs.Comparison
