module

public import SigmaModel.Statements.Cal.Assembly
public import SigmaModel.Statements.Cal.Cancel
public import SigmaModel.Proofs.Cal.ScalarBump.Split
import SigmaModel.Proofs.Cal.EndBond
import SigmaModel.Proofs.Cal.Support.Step
import SigmaModel.Proofs.Cal.WeightedAverage.Average
import SigmaModel.Proofs.Compact.GridFacts.Weights

/-!
# `CalScalarBump`: one deterministic lambda for all moments, accuracies and reverse runs

Target `CalScalarBump.proof_of`, Paper 2 Proposition p.cal.scalar, the clause at P2:L4988–4991,
proof Step 6 at P2:L5113–5124.

`lambda i` is the ratio of the two conditional means from a constant configuration
`⌈log² b_i⌉` levels after `i` (`lamOf`). From an arbitrary supported end, the bump average of
`U_i - lambda v_i` splits on that level `w` into the average of the conditional mean, which the
cancellation lemma bounds through the rank-one test, and the average of the centred field, which
the posterior covariance bound and the squared weights of the extra averages make small.

Open inputs, taken as hypotheses: `CalScalarControlled`, `CalScalarMoments`,
`CalPosteriorAgreement`, `CalPosteriorCovariance`, `CalCancel` and `CalBonds`.
-/

public section

namespace SigmaModel

namespace CalScalarBump

open MeasureTheory ProbabilityTheory Filter
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal NNReal RealInnerProductSpace Topology

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true} {r : Rules}

/-- The conclusion of `CalCancel` for one rule, above the threshold `H₀`. -/
@[expose] def Cancels (r : Rules) (H₀ : ℝ) : Prop :=
  ∀ (Cp : ℝ≥0 → ℝ), (∀ p ≥ 1, 0 < Cp p) →
    ∀ (p : ℝ≥0), 1 ≤ p → ∀ (N : ℝ), 0 < N →
    ∀ (l : ℕ) (B C c : ℝ) (P : ℕ), 0 < B → 0 < C → 0 < c →
    ∃ Dmin : ℝ, 0 < Dmin ∧ ∀ Dlag ≥ Dmin,
    ∃ b₀ C₁ : ℝ, 1 ≤ b₀ ∧ 0 < C₁ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r →
    ∀ (i₀ i₁ : Fin (s.J+1)), i₀ < i₁ →
    let b := D.b i₀.val
    b₀ ≤ b →
    (i₁.val-i₀.val = ⌈Dlag*Real.log b⌉₊ ∨ i₁.val-i₀.val = longLag b) →
    ∀ (mode : Option Bool)
      (child : ∀ i : Fin s.J, s.LevelSite true i.succ → s.LevelSite true i.castSucc)
      (F : TensorTests s l), TestPropagation r E mode child l i₀ i₁ F →
    TestBounds D r l i₀ i₁ B C c P F →
    (∀ y e, F i₁ y (fun _ => e) = 0) →
    ∀ ν : Measure (Level s true i₁), Cal.Supported ν (levelSupport D r.t true i₁) →
    let μ := E.restart i₁ ν
    (∀ q : ℝ≥0, 1 ≤ q → bondLp true i₁ hs μ q ≤ Cp q * spinNoise (D.b i₁.val)) →
    fieldLpLe μ p (fun z y => F i₁ y (z.v i₁)) (C₁*b^(-N))

/-- The inputs of the estimate for one rule, above the threshold `H₀`. -/
structure Inputs (r : Rules) (H₀ : ℝ) : Prop where
  supp : ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r → StepSupport E r
  ctl : ∃ C : ℝ, 0 < C ∧ ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r → ControlledAt E r 1 C
  mom : ∀ q : ℝ≥0, 1 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r → Moments E r q C
  agree : ∃ C c : ℝ, ∃ P : ℕ, 0 < C ∧ 0 < c ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r → Agreement E r C c P
  cov : ∃ C c : ℝ, ∃ P : ℕ, 0 < C ∧ 0 < c ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r → Covariance E r C c P
  bonds : ∀ q : ℝ≥0, 1 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r → BondsAt E r q C
  cancel : Cancels r H₀
  qhalf : ∀ g : Grid, g.Legal → g.L = r.L → ∀ Y x, g.Q r.φ Y x ≤ 1/2

/-- The ratio tends to one, uniformly in the chain. -/
theorem good_levels (hr : r.Valid) {H H₀ : ℝ} (I : Inputs r H₀) (hHH : H₀ ≤ H) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ bstar : ℝ, ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
      ∀ E : Reference D true, E.Valid r → ∀ i : Fin (s.J+1), bstar ≤ D.b i.val →
        ∃ w : Fin (s.J+1), GoodLevel E r i w ε := by
  obtain ⟨Cc, hCc, hctl⟩ := I.ctl
  obtain ⟨Cb, hCb, hbd⟩ := I.bonds 1 le_rfl
  exact ratio_good hr hCc.le hCb.le hHH hctl hbd hε

/-- Moment families for the bonds on every level of a run from the end. -/
theorem bond_family (hr : r.Valid) {H H₀ : ℝ} (I : Inputs r H₀) (hH : 1 ≤ H) (hHH : H₀ ≤ H) :
    ∃ Cp : ℝ≥0 → ℝ, (∀ q ≥ 1, 0 < Cp q) ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
      ∀ E : Reference D true, E.Valid r →
      ∀ ν : Measure (Level s true (Fin.last s.J)),
        Cal.Supported ν (levelSupport D r.t true (Fin.last s.J)) →
      ∀ (w : Fin (s.J+1)) (q : ℝ≥0), 1 ≤ q →
        bondLp true w hs (E.restart w ((E.fromEnd ν).map (Run.v w))) q ≤
          Cp q * spinNoise (D.b w.val) := by
  obtain ⟨Ce, hCe, hend⟩ := CalEndBondBound.proof r hr H hH
  have h := I.bonds
  choose Cb hCb hbd using h
  refine ⟨fun q => if h : 1 ≤ q then Cb q h + Ce q * √(r.CL * H) else 1, fun q hq => ?_,
    fun s hs D hsH E hE ν hν w q hq => ?_⟩
  · have h1 := hCb q hq
    have h2 := (hCe q hq).le
    simp only [dite_eq_left hq]
    positivity
  · have hH0 : H₀ ≤ s.H := hsH ▸ hHH
    have he : bondLp true (Fin.last s.J) hs (E.fromEnd ν) q ≤
        Ce q * spinNoise (D.b (Fin.last s.J).val) := (hend s hs D hsH E hE ν hν).2 q hq
    have h := start_bond hr hE (I.supp s hs D hH0 E hE) (hsH ▸ hH) ν hν w (hCe q hq).le
      (hbd q hq s hs D hH0 E hE) he
    rw [hsH] at h
    simp only [dite_eq_left hq]
    exact h

/-- The conditional mean: the cancellation lemma on the rank-one test, P2:L5120–5122. -/
theorem mean_bound (hr : r.Valid) {H H₀ : ℝ} (I : Inputs r H₀) (hH : 1 ≤ H) (hHH : H₀ ≤ H)
    (p : ℝ≥0) (hp : 1 ≤ p) (M : ℝ) (hM : 0 < M) :
    ∃ b₀ C : ℝ, 1 ≤ b₀ ∧ 0 < C ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
      ∀ E : Reference D true, E.Valid r →
      ∀ ν : Measure (Level s true (Fin.last s.J)),
        Cal.Supported ν (levelSupport D r.t true (Fin.last s.J)) →
      ∀ (i w j : Fin (s.J+1)), GoodLevel E r i w 1 → b₀ ≤ D.b i.val → w ≤ j →
      ∀ y : s.LevelSite true j,
        eLpNorm (fun z => bumpAverage s hs true r.φ w j (fun x =>
            G0 E r i w x (z.v w) - lamOf E r i • G1 E r i w x (z.v w)) y) p
          (E.restart w ((E.fromEnd ν).map (Run.v w))) ≤
            ENNReal.ofReal (C * (D.b i.val)^(-M)) := by
  have hCL := CL_pos hr
  obtain ⟨C1, -, hm1⟩ := I.mom 1 le_rfl
  obtain ⟨C4, -, hm4⟩ := I.mom 4 (by norm_num)
  obtain ⟨Ca, ca, Pa, hCa, hca, hag⟩ := I.agree
  obtain ⟨Cp, hCp, hbond⟩ := bond_family hr I hH hHH
  have hn : (0 : ℝ) < r.n := by
    have : 0 < r.n := lt_of_lt_of_le (by norm_num) hr.1
    exact_mod_cast this
  set CT := 3 * (r.n : ℝ) * (|C4| + 1) * Ca * 2^Pa * (r.CL^2)^Pa with hCT
  have hCT0 : 0 < CT := by
    rw [hCT]
    positivity
  obtain ⟨Dmin, -, hc⟩ := I.cancel Cp hCp p hp M hM 1 (|C1| + 2) CT ca Pa
    (by positivity) hCT0 hca
  obtain ⟨b₀, C, hb₀, hC, hcancel⟩ := hc Dmin le_rfl
  refine ⟨b₀, C, hb₀, hC, fun s hs D hsH E hE ν hν i w j G hbc hwj y => ?_⟩
  have hH0 : H₀ ≤ s.H := hsH ▸ hHH
  have hsH0 : 0 ≤ s.H := hsH ▸ zero_le_one.trans hH
  have hb0 : 0 < D.b i.val := zero_lt_one.trans_le (hb₀.trans hbc)
  have hiw := G.le
  have hwlag : w.val = i.val + longLag (D.b i.val) := G.lag
  have hiw' : i < w := by
    have := longLag_pos hb0.le
    rw [Fin.lt_def]
    omega
  have hlam : |lamOf E r i| ≤ 2 := by
    have h1 := abs_sub_abs_le_abs_sub (lamOf E r i) 1
    have h2 := G.close
    rw [abs_one] at h1
    linarith
  have hsupp := I.supp s hs D hH0 E hE
  have hbk (k : Fin (s.J+1)) (hik : i ≤ k) :
      0 ≤ D.b k.val ∧ D.b k.val ≤ r.CL^2 * D.b i.val :=
    ⟨hsH0.trans (clock hr hE k).1, b_le_of_le hr hE hik⟩
  have htb : TestBounds D r 1 i w (|C1| + 2) CT ca Pa (test E r i (lamOf E r i)) := by
    have h := test_bounds (w := w) hr hE hsupp hlam (hm1 s hs D hH0 E hE) (hm4 s hs D hH0 E hE)
      hCa (hag s hs D hH0 E hE) hb0 hbk
    have hsn : s.n = r.n := hE.1.1
    rwa [hsn] at h
  have hconst (y : s.LevelSite true w) (e : Sph s.n) :
      test E r i (lamOf E r i) w y (fun _ => e) = 0 := by
    have h := test_const hr hE hsupp hiw G.den y e
    rwa [← G.eq] at h
  have hA := hcancel s hs D hH0 E hE i w hiw' hbc (Or.inr (show w.val - i.val = _ by omega))
    (some true) (fun _ _ => (0, 0)) (test E r i (lamOf E r i))
    (test_propagation hr hE hsupp i w _) htb hconst _
    (end_supported hE ν hν w) (fun q hq => hbond s hs D hsH E hE ν hν w q hq)
  exact mean_le hr hE hwj hp _ hA y

/-- The centred field: covariance summation after the extra averages, P2:L5123–5124. -/
theorem centred_bound (hr : r.Valid) {H H₀ : ℝ} (I : Inputs r H₀) (hH : 1 ≤ H) (hHH : H₀ ≤ H)
    (p : ℝ≥0) (hp : 2 ≤ p) (M : ℝ) :
    ∃ b₀ C : ℝ, 1 ≤ b₀ ∧ 0 < C ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
      ∀ E : Reference D true, E.Valid r →
      ∀ ν : Measure (Level s true (Fin.last s.J)),
        Cal.Supported ν (levelSupport D r.t true (Fin.last s.J)) →
      ∀ (i w j : Fin (s.J+1)), GoodLevel E r i w 1 → b₀ ≤ D.b i.val →
        j.val - i.val = bumpLag (D.b i.val) → w ≤ j →
      ∀ y : s.LevelSite true j,
        eLpNorm (fun z => bumpAverage s hs true r.φ w j (fun x =>
            Zfield D r i w (lamOf E r i) x z -
              (G0 E r i w x (z.v w) - lamOf E r i • G1 E r i w x (z.v w))) y) p
          (E.restart w ((E.fromEnd ν).map (Run.v w))) ≤
            ENNReal.ofReal (C * (D.b i.val)^(-M)) := by
  have hCL := CL_pos hr
  have hp1 : (1 : ℝ≥0) ≤ p := one_le_two.trans hp
  obtain ⟨C1, -, hm1⟩ := I.mom 1 le_rfl
  obtain ⟨C4, -, hm4⟩ := I.mom 4 (by norm_num)
  obtain ⟨C2, -, hm2⟩ := I.mom (2 * p) (hp1.trans (le_mul_of_one_le_left' one_le_two))
  obtain ⟨Cv, cv, Pv, hCv, hcv, hcov⟩ := I.cov
  obtain ⟨Cw, hCw, hw⟩ := CalWeightedAverage.proof.{0} cv hcv
  have hweight : Weighted cv Cw := hw
  set A := Cw * ((r.n : ℝ) * (9 * ((|C4| + 1)^2 * (Cv * (r.CL^2)^Pv * 3^Pv)))) + 1 with hA
  have hA0 : 0 < A := by
    rw [hA]
    positivity
  set a := (1 : ℝ)/((p : ℝ)-1) with ha
  have ha0 : 0 < a := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    exact div_pos one_pos (by linarith)
  obtain ⟨bg, hbg⟩ := eventually_atTop.1 (eventually_gain (A := A) (P := (Pv : ℝ)) (M := M) ha0 hA0)
  set M0 := |C2| + |C1| + 4 with hM0
  have hM00 : 0 < M0 := by positivity
  refine ⟨max bg 1, M0 ^ (1 - a), le_max_right _ _, Real.rpow_pos_of_pos hM00 _,
    fun s hs D hsH E hE ν hν i w j G hbig hlagj hwj y => ?_⟩
  have hH0 : H₀ ≤ s.H := hsH ▸ hHH
  have hsH0 : 0 ≤ s.H := hsH ▸ zero_le_one.trans hH
  have hb0 : 0 < D.b i.val := zero_lt_one.trans_le ((le_max_right _ _).trans hbig)
  have hiw := G.le
  have hwlag : w.val = i.val + longLag (D.b i.val) := G.lag
  have hlam : |lamOf E r i| ≤ 2 := by
    have h1 := abs_sub_abs_le_abs_sub (lamOf E r i) 1
    have h2 := G.close
    rw [abs_one] at h1
    linarith
  have hbw : D.b w.val ≤ r.CL^2 * D.b i.val := b_le_of_le hr hE hiw
  have hbw0 : 0 ≤ D.b w.val := hsH0.trans (clock hr hE w).1
  have hQ (k : Fin s.J) (Y X) : (s.grid hs true k).Q r.φ Y X ≤ 1/2 :=
    I.qhalf _ (legal hE k) hE.1.2.1 Y X
  refine centred_le hE _ (zero_lt_one.trans_le hp1).ne' _ (end_supported hE ν hν w) y
    fun W hW => ?_
  refine (fluctuation hr hE hiw hwj hp hlam (hm1 s hs D hH0 E hE) (hm4 s hs D hH0 E hE)
    (hm2 s hs D hH0 E hE) hCv.le (hcov s hs D hH0 E hE) hCw.le hweight (by norm_num) hQ hb0
    hbw0 W hW y).trans (ENNReal.ofReal_le_ofReal ?_)
  have hgap : logScale (D.b i.val) ^ 2 - 1 ≤ ((j.val - w.val : ℕ) : ℝ) := by
    have h3 : j.val - w.val = bumpLag (D.b i.val) - longLag (D.b i.val) := by
      have h4 : w.val ≤ j.val := hwj
      omega
    rw [h3, Nat.cast_sub (longLag_le_bumpLag _)]
    exact lag_gap _
  have hsn : s.n = r.n := hE.1.1
  rw [hsn, ← ha, ← hM0]
  exact gain_bound hb0.le hbw0 hbw hCw.le hCv.le hM00.le ha0.le
    (hbg _ ((le_max_left _ _).trans hbig) _ hgap)

/-- The averaged error from an arbitrary supported end, P2:L5120–5124. -/
theorem estimate (hr : r.Valid) {H H₀ : ℝ} (I : Inputs r H₀) (hH : 1 ≤ H) (hHH : H₀ ≤ H)
    (p : ℝ≥0) (M : ℝ) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
      ∀ (E : Reference D true), E.Valid r →
      ∀ ν : Measure (Level s true (Fin.last s.J)),
        Cal.Supported ν (levelSupport D r.t true (Fin.last s.J)) →
      ∀ (i j : Fin (s.J+1)), k₀ ≤ depth i → i ≤ j →
        j.val - i.val = bumpLag (D.b i.val) →
        fieldLpLe (E.fromEnd ν) p
          (fun z => bumpAverage s hs true r.φ i j
            (fun x => z.U D i x - lamOf E r i • (z.v i x : Amb s.n)))
          (C * (D.b i.val)^(-M)) := by
  have hCL := CL_pos hr
  set p' : ℝ≥0 := max p 2 with hp'
  have hp'2 : (2 : ℝ≥0) ≤ p' := le_max_right _ _
  have hp'1 : (1 : ℝ≥0) ≤ p' := one_le_two.trans hp'2
  obtain ⟨b1, C1, hb1, hC1, hmean⟩ := mean_bound hr I hH hHH p' hp'1 M hM
  obtain ⟨b2, C2, -, hC2, hcent⟩ := centred_bound hr I hH hHH p' hp'2 M
  obtain ⟨bstar, hstar⟩ := good_levels hr I hHH one_pos
  set bbig := max bstar (max b1 b2) with hbbig
  refine ⟨C2 + C1, add_pos hC2 hC1, ⌈r.CL * bbig⌉₊,
    fun s hs D hsH E hE ν hν i j hk hij hlagj y => ?_⟩
  have hH0 : H₀ ≤ s.H := hsH ▸ hHH
  have hsH0 : 0 ≤ s.H := hsH ▸ zero_le_one.trans hH
  have hbig : bbig ≤ D.b i.val := large_of_depth hr hE hsH0 hk
  have hbs : bstar ≤ D.b i.val := (le_max_left _ _).trans hbig
  have hbc : b1 ≤ D.b i.val := ((le_max_left _ _).trans (le_max_right _ _)).trans hbig
  have hbg : b2 ≤ D.b i.val := ((le_max_right _ _).trans (le_max_right _ _)).trans hbig
  have hb0 : 0 < D.b i.val := zero_lt_one.trans_le (hb1.trans hbc)
  obtain ⟨w, G⟩ := hstar s hs D hsH E hE i hbs
  have hiw := G.le
  have hwj : w ≤ j := by
    have h1 := longLag_le_bumpLag (D.b i.val)
    have h2 : i.val ≤ j.val := hij
    have h3 : w.val = i.val + longLag (D.b i.val) := G.lag
    rw [Fin.le_def]
    omega
  have hsupp := I.supp s hs D hH0 E hE
  have hν' := end_supported hE ν hν w
  have := hν.1
  have := hν'.1
  have : IsProbabilityMeasure (E.fromEnd ν) := isProb_restart hE _ ν
  have : IsProbabilityMeasure (E.restart w ((E.fromEnd ν).map (Run.v w))) :=
    isProb_restart hE w _
  have hp'e : (1 : ℝ≥0∞) ≤ p' := by exact_mod_cast hp'1
  have hpp' : (p : ℝ≥0∞) ≤ p' := by exact_mod_cast le_max_left p 2
  have hbM : 0 ≤ (D.b i.val)^(-M) := Real.rpow_nonneg hb0.le _
  have hA := hmean s hs D hsH E hE ν hν i w j G hbc hwj y
  have hB := hcent s hs D hsH E hE ν hν i w j G hbg hlagj hwj y
  have hfin : eLpNorm (fun z => bumpAverage s hs true r.φ i j
      (fun x => z.U D i x - lamOf E r i • (z.v i x : Amb s.n)) y) p (E.fromEnd ν) ≤
        ENNReal.ofReal ((C2 + C1) * (D.b i.val)^(-M)) := by
    refine (eLpNorm_le_eLpNorm_of_exponent_le hpp').trans ?_
    rw [error_restart hE hsupp ν hν hiw]
    have hsplit := funext fun z : Run s true => average_split (D := D) (r := r) hiw hwj
      (lamOf E r i) (fun x => G0 E r i w x (z.v w) - lamOf E r i • G1 E r i w x (z.v w)) y z
    rw [hsplit, add_mul,
      ENNReal.ofReal_add (mul_nonneg hC2.le hbM) (mul_nonneg hC1.le hbM)]
    exact (eLpNorm_add_le hp'e).trans (add_le_add hB hA)
  exact ⟨hfin.trans_lt ENNReal.ofReal_lt_top,
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg (add_nonneg hC2.le hC1.le) hbM) hfin⟩

/-- The bump weights are at most one half in the range of the large rules. -/
theorem forLargeRules_Q : ForLargeRules fun r =>
    ∀ g : Grid, g.Legal → g.L = r.L → ∀ Y x, g.Q r.φ Y x ≤ 1/2 := by
  intro k _ hφ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨B, hB, h⟩ := CompactGridFacts.Q_uniform hφ
  refine ⟨max 80 (⌈2 * B⌉₊ + 2), le_trans (by norm_num) (le_max_left _ _),
    fun L hL _ core hk hcL _ _ _ _ _ _ _ => ⟨1, one_pos, fun _ _ _ => ⟨1, one_pos,
      fun r hr _ _ _ _ _ _ _ _ g hg hgL Y x => ?_⟩⟩⟩
  have hcore : core.φ = k.φ := congrArg (fun z => z.2.1) hk
  have hrφ : r.φ = k.φ := (congrArg RuleCore.φ hr).trans hcore
  have hgL' : g.L = L := hgL.trans ((congrArg RuleCore.L hr).trans hcL)
  have h80 : 80 ≤ g.L := hgL' ▸ (le_max_left _ _).trans hL
  have h2B : 2 * B ≤ (g.L : ℝ) := by
    have h1 : ⌈2 * B⌉₊ ≤ g.L := by
      have := (le_max_right _ _).trans hL
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have h1 : (1 : ℝ) ≤ g.L := by exact_mod_cast le_trans (by norm_num : 1 ≤ 80) h80
  rw [hrφ]
  refine (h g hg h80 Y x).trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end CalScalarBump

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal CalScalarBump
open scoped ENNReal NNReal

/-- One deterministic lambda for all moments, accuracies and reverse runs, P2:L4988–4991,
L5113–5124. -/
theorem CalScalarBump.proof_of (h₁ : CalScalarControlled.Stmt) (h₂ : CalScalarMoments.Stmt)
    (h₃ : CalPosteriorAgreement.Stmt) (h₄ : CalPosteriorCovariance.Stmt) (h₅ : CalCancel.Stmt)
    (h₆ : CalBonds.Stmt) : CalScalarBump.Stmt := by
  unfold CalScalarControlled.Stmt at h₁
  unfold CalScalarMoments.Stmt at h₂
  unfold CalPosteriorAgreement.Stmt at h₃
  unfold CalPosteriorCovariance.Stmt at h₄
  unfold CalCancel.Stmt at h₅
  unfold CalBonds.Stmt at h₆
  unfold CalScalarBump.Stmt
  refine Cal.forLargeRules_mono (fun r hr h => ?_)
    (Cal.forLargeRules_and h₁ (Cal.forLargeRules_and h₂ (Cal.forLargeRules_and h₃
      (Cal.forLargeRules_and h₄ (Cal.forLargeRules_and h₅
        (Cal.forLargeRules_and h₆ forLargeRules_Q))))))
  obtain ⟨⟨H1, hH1, a1⟩, ⟨H2, -, a2⟩, ⟨Ca, ca, Pa, hCa, hca, H3, -, a3⟩,
    ⟨Cv, cv, Pv, hCv, hcv, H4, -, a4⟩, ⟨H5, -, a5⟩, ⟨H6, -, a6⟩, hQ⟩ := h
  obtain ⟨H7, -, a7⟩ := stepSupport_of CalReverseStepSupport.proof hr
  set H₀ := max H1 (max H2 (max H3 (max H4 (max H5 (max H6 H7))))) with hH₀
  have l1 : H1 ≤ H₀ := le_max_left _ _
  have l2 : H2 ≤ H₀ := by simp only [hH₀, le_max_iff, le_refl, true_or, or_true]
  have l3 : H3 ≤ H₀ := by simp only [hH₀, le_max_iff, le_refl, true_or, or_true]
  have l4 : H4 ≤ H₀ := by simp only [hH₀, le_max_iff, le_refl, true_or, or_true]
  have l5 : H5 ≤ H₀ := by simp only [hH₀, le_max_iff, le_refl, true_or, or_true]
  have l6 : H6 ≤ H₀ := by simp only [hH₀, le_max_iff, le_refl, true_or, or_true]
  have l7 : H7 ≤ H₀ := by simp only [hH₀, le_max_iff, le_refl, or_true]
  have I : Inputs r H₀ :=
    { supp := fun s hs D hH => a7 s hs D (l7.trans hH)
      ctl := by
        obtain ⟨C, hC, h⟩ := a1 (fun _ => 1) (fun _ _ => one_pos) 1 le_rfl
        exact ⟨C, hC, fun s hs D hH => h s hs D (l1.trans hH)⟩
      mom := fun q hq => by
        obtain ⟨C, hC, h⟩ := a2 q hq
        exact ⟨C, hC, fun s hs D hH => h s hs D (l2.trans hH)⟩
      agree := ⟨Ca, ca, Pa, hCa, hca, fun s hs D hH => a3 s hs D (l3.trans hH)⟩
      cov := ⟨Cv, cv, Pv, hCv, hcv, fun s hs D hH => a4 s hs D (l4.trans hH)⟩
      bonds := fun q hq => by
        obtain ⟨C, hC, h⟩ := a6 q hq
        exact ⟨C, hC, fun s hs D hH => h s hs D (l6.trans hH)⟩
      cancel := fun Cp hCp p hp N hN l B C c P hB hC hc => by
        obtain ⟨Dmin, hD, h⟩ := a5 Cp hCp p hp N hN l B C c P hB hC hc
        refine ⟨Dmin, hD, fun Dlag hDl => ?_⟩
        obtain ⟨b₀, C₁, hb₀, hC₁, h⟩ := h Dlag hDl
        exact ⟨b₀, C₁, hb₀, hC₁, fun s hs D hH => h s hs D (l5.trans hH)⟩
      qhalf := hQ }
  have hH₀1 : 1 ≤ H₀ := hH1.trans l1
  refine ⟨H₀, hH₀1, fun H hH => ⟨fun _ _ _ E i => lamOf E r i, fun ε hε => ?_,
    fun p _ M hM => estimate hr I (hH₀1.trans hH) hH p M hM⟩⟩
  obtain ⟨bstar, h⟩ := good_levels hr I hH hε
  refine ⟨⌈r.CL * bstar⌉₊, fun s hs D hsH E hE i hk => ?_⟩
  obtain ⟨w, G⟩ := h s hs D hsH E hE i
    (large_of_depth hr hE (hsH ▸ zero_le_one.trans (hH₀1.trans hH)) hk)
  exact ⟨G.room, G.close⟩

end SigmaModel
