module

public import SigmaModel.Proofs.Stiff.RegularAgreement.Assembly
public import SigmaModel.Proofs.Stiff.RegularAgreement.Quadratic
public import SigmaModel.Proofs.Compact.Profiles.PassProfile
public import SigmaModel.Statements.Stiff.Regular
public import SigmaModel.Statements.Stiff.Convexity
public import SigmaModel.Statements.Stiff.Locality

/-!
# RegularAgreementEstimate from locality of the output jets (P2:L2679–2706)

The estimate follows from `RegularOutputLocality`, which is the content of P2:L2679–2694, from
`ConditionalInterpolation`, which supplies the moments of the penalty, and from
`RegularNinthDerivative`. The two last statements ask for the bounds on the block side and on the
radii, which are chosen here together. These three statements are hypotheses.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped NNReal

namespace SigmaModel.RegularAgreement

variable {g : Grid} {d : ℕ}

/-- A single size bound for the orders up to eight serves as the incoming size function. -/
private theorem input_const (D : ConditionalData g d) {c B a csp M' p Cc ac Ch ch vh Mx : ℝ}
    {M Ader : ℕ → ℝ} {j : ℕ} (h : D.Input c B a csp M' p Cc ac Ch ch vh M Ader j)
    (hM : ∀ m, 1 ≤ m → m ≤ 8 → M (max 4 m) ≤ Mx) :
    D.Input c B a csp M' p Cc ac Ch ch vh (fun _ => Mx) Ader j := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨s1, s2, s3, s4⟩, h7, h8, h9⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ⟨s1, s2, s3, fun m hm1 hm8 I v hv q hq => ?_⟩, h7, h8, h9⟩
  obtain ⟨hsize, hagree⟩ := s4 m hm1 hm8 I v hv q hq
  exact ⟨hsize.trans (mul_le_mul_of_nonneg_right (hM m hm1 hm8) (Real.exp_nonneg _)), hagree⟩

/-- The penalty moment which the ninth derivative bound asks for, from the interpolation
between a field and itself. -/
private theorem penalty_moment (D : ConditionalData g d) {γ cstar Cstar C c₁ : ℝ}
    {Cp : ℝ≥0 → ℝ} (V : Config g.Y (d+1)) (E : Frame d g.X) (N : ℕ)
    (h : let W := D.interpolate V V E E (some N) 0
      let μ := euclidLaw D.b W
      EuclidPotential W γ ∧ ConditionalRange cstar Cstar W ∧
      MeasureTheory.IsProbabilityMeasure μ ∧
      (∀ x, (some N : Option ℕ) = none → μ {z | D.tests.τ/32 < ‖euclidSite z x‖} ≤
        ENNReal.ofReal (C*Real.exp (-c₁*D.b*D.tests.τ^2))) ∧
      ∀ p₁ : ℝ≥0, 2 ≤ p₁ → ∀ x,
        MeasureTheory.MemLp (fun z => euclidSite z x) (p₁ : ENNReal) μ ∧
        euclidLp μ p₁ (fun z => euclidSite z x) ≤ Cp p₁ ∧
        ∀ m : ℕ, (some N : Option ℕ) = some m →
          let v := (1-(0:ℝ)) • D.centreCoord V E x + (0:ℝ) • D.centreCoord V E x
          let f := fun z => 1 + wallApprox D.tests D.wallCut m
            (radialChord D.radial (euclidSite z x) v)
          MeasureTheory.MemLp f (p₁ : ENNReal) μ ∧ euclidLp μ p₁ f ≤ Cp p₁*(1+D.b))
    (x : g.X) :
    let f := fun z => 1 + wallApprox D.tests D.wallCut N
      (radialChord D.radial (euclidSite z x) (D.centreCoord V E x))
    MeasureTheory.MemLp f 20 (euclidLaw D.b (D.WM V E N)) ∧
      euclidLp (euclidLaw D.b (D.WM V E N)) 20 f ≤ Cp 20 * (1+D.b) := by
  have hW : D.interpolate V V E E (some N) 0 = D.WM V E N := by
    funext z
    simp only [ConditionalData.interpolate, ConditionalData.WM, ConditionalData.J,
      Pi.add_apply, sub_zero, one_mul, zero_mul, add_zero, one_smul, zero_smul]
    ring
  have hv : (1-(0:ℝ)) • D.centreCoord V E x + (0:ℝ) • D.centreCoord V E x =
      D.centreCoord V E x := by
    rw [sub_zero, one_smul, zero_smul, add_zero]
  have h' := (h.2.2.2.2 20 (by norm_num) x).2.2 N rfl
  simp only [hv, hW] at h'
  exact_mod_cast h'

/-- The agreement estimate of p.grad.regular from the locality of the output energy and the two
statements on the conditional integral. -/
theorem of_outputLocality (hloc : RegularOutputLocality.Stmt) (hI : ConditionalInterpolation.Stmt)
    (h9 : RegularNinthDerivative.Stmt) : RegularAgreementEstimate.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha hvh
  obtain ⟨crate, hcrate, hloc⟩ := hloc d hd φ hφ c B a vh hc hB ha hvh
  obtain ⟨χ₁⟩ := CompactPassProfileExists.proof (1/32) (1/16) (by norm_num)
  obtain ⟨χ₂⟩ := CompactPassProfileExists.proof (1/4) (1/2) (by norm_num)
  obtain ⟨cstar, Cstar, _, _, hI⟩ := hI d hd φ hφ c B a vh hc hB ha hvh χ₁ χ₂
  obtain ⟨P, hP, h9⟩ := h9 d hd
  refine ⟨min crate a, lt_min hcrate ha, fun rate hrate hra csp hcsp _ => ?_⟩
  obtain ⟨LG, hLG, hloc⟩ := hloc csp hcsp
  obtain ⟨LI, _, hI⟩ := hI csp hcsp
  obtain ⟨LN, _, h9⟩ := h9 φ hφ c B a vh hc hB ha hvh χ₁ χ₂ csp hcsp
  refine ⟨max LG (max LI LN), hLG.trans (le_max_left _ _), fun L hL h8 M hM => ?_⟩
  have hLI : LI ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLN : LN ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  set Mx := M 4 + M 5 + M 6 + M 7 + M 8 with hMx
  have hMx0 : 0 < Mx := by
    have := hM 4
    have := hM 5
    have := hM 6
    have := hM 7
    have := hM 8
    positivity
  have hMle : ∀ m, 1 ≤ m → m ≤ 8 → M (max 4 m) ≤ Mx := by
    intro m hm1 hm8
    have := hM 4
    have := hM 5
    have := hM 6
    have := hM 7
    have := hM 8
    interval_cases m <;> norm_num [hMx] <;> linarith
  obtain ⟨K, hK, hloc⟩ := hloc L ((le_max_left _ _).trans hL) h8 M hM
  choose Cq hCq hquad using fun m => quadratic_jet_agreement (d+1) m
  set Cm := ∑ m ∈ Finset.range 9, Cq m with hCm
  have hCm0 : 0 ≤ Cm := Finset.sum_nonneg fun m _ => hCq m
  obtain ⟨S, hS1, hS⟩ := CompactLocalCentres.exp_siteDist_sum (half_pos hrate)
  set Q := 2 * Cm * (2*(2+B)) * S with hQ
  have hQ0 : 0 ≤ Q := by
    have : 0 ≤ S := by linarith
    positivity
  refine ⟨Real.sqrt (K*(2*Mx+Q)) + Q + 1, P, by positivity, hP,
    fun M' p Cc ac Cschur hM' hp hCc hac _ => ?_⟩
  obtain ⟨τG, σG, hτG, hσG, hσG1, hloc⟩ := hloc M' p Cc ac hM' hp hCc hac
  obtain ⟨τI, σI, hτI, hσI, _, hI⟩ :=
    hI L hLI h8 Mx M' p Cc ac hMx0 hM' hp hCc hac
  obtain ⟨τN, σN, hτN, _, hσN, _, h9⟩ := h9 L hLN h8 M hM M' p Cc ac hM' hp hCc hac
  refine ⟨min (min τG τI) (min τN 1), min σG (min σI σN),
    lt_min (lt_min hτG hτI) (lt_min hτN one_pos), lt_min hσG (lt_min hσI hσN),
    (min_le_left _ _).trans_lt hσG1, fun tests ht hr j Ader Ch ch hCh hch => ?_⟩
  obtain ⟨hτ, hτle, hσ, hσle, hδ1, hδ2⟩ := hr
  have hτG' : tests.τ ≤ τG := hτle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτI' : tests.τ ≤ τI := hτle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτN' : tests.τ ≤ τN := hτle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ1 : tests.τ ≤ 1 := hτle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrG : ConditionalRadii tests τG σG :=
    ⟨hτ, hτG', hσ, hσle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hτ.le), hδ1, hδ2⟩
  have hrI : ConditionalRadii tests τI σI :=
    ⟨hτ, hτI', hσ, hσle.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) hτ.le), hδ1, hδ2⟩
  have hrN : ConditionalRadii tests τN σN :=
    ⟨hτ, hτN', hσ, hσle.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) hτ.le), hδ1, hδ2⟩
  obtain ⟨χ₃⟩ := CompactPassProfileExists.proof (2*tests.σ^2) (4*tests.σ^2)
    (by nlinarith [sq_pos_of_pos hσ])
  obtain ⟨χ₄⟩ := CompactPassProfileExists.proof 1 2 (by norm_num)
  obtain ⟨bG, hbG, hloc⟩ := hloc tests ht hrG j Ader Ch ch hCh hch
  obtain ⟨bI, CI, c₁, _, _, _, Cp, hCp, hI⟩ := hI tests ht hrI χ₃ χ₄ j Ader Ch ch hCh hch
  obtain ⟨bN, C9, _, hC9, h9⟩ :=
    h9 tests ht hrN χ₃ χ₄ j Ader Ch ch hCh hch (Cp 20) (hCp 20)
  have hKM : 0 ≤ K*(1+M') := mul_nonneg hK.le (by linarith)
  refine ⟨max (max bG (max bI bN)) (max Cschur 1),
    2048*(K*(1+M'))/tests.τ + 256*C9 + Q + 2*Mx,
    (le_max_right _ _).trans (le_max_right _ _), ?_, ?_⟩
  · have : 0 ≤ 2048*(K*(1+M'))/tests.τ := div_nonneg (by linarith) hτ.le
    linarith
  intro grid hgrid D hDφ hDt hb hin θ hθ1 hθ2 hout K' _ hschur hsize V hV V' hV' m hm1 hm8
    I v hv i l hagree
  have hbG' : bG ≤ D.b := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
  have hbIN : max bI bN ≤ D.b := ((le_max_right _ _).trans (le_max_left _ _)).trans hb
  have hbI' : bI ≤ D.b := (le_max_left _ _).trans hbIN
  have hbN' : bN ≤ D.b := (le_max_right _ _).trans hbIN
  have hbC : Cschur ≤ D.b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hb1 : 1 ≤ D.b := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  have hlocD := hloc grid hgrid D hDφ hDt hbG' hin θ hθ1 hθ2 hout
  subst hDt
  -- the fixed rules replace those of `D`, on which the output does not depend
  set D' : ConditionalData grid d :=
    ⟨D.φ, D.tests, D.b, D.incoming, D.centres, D.Z, χ₁, χ₂, χ₃, χ₄⟩ with hD'
  have hin' : D'.Input c B a csp M' p Cc ac Ch ch vh M Ader j := hin
  have hinc : D'.Input c B a csp M' p Cc ac Ch ch vh (fun _ => Mx) Ader j :=
    input_const D' hin' hMle
  have hout' : D'.outputRegular θ := hout
  have hmom : ∀ W ∈ chart (2*D.tests.τ), ∀ E : Frame d grid.X,
      Stiff.IsFrame (D'.pred W) E → ∀ N : ℕ, ∀ x,
        let f := fun z => 1 + wallApprox D'.tests D'.wallCut N
          (radialChord D'.radial (euclidSite z x) (D'.centreCoord W E x))
        MeasureTheory.MemLp f 20 (euclidLaw D'.b (D'.WM W E N)) ∧
          euclidLp (euclidLaw D'.b (D'.WM W E N)) 20 f ≤ Cp 20 * (1+D'.b) := by
    intro W hW E hE N x
    exact penalty_moment D' W E N
      (hI grid hgrid D' hDφ rfl rfl rfl HEq.rfl rfl hbI' hinc W hW W hW E E hE hE 0
        le_rfl zero_le_one (some N)) x
  have hnine := h9 grid hgrid D' θ hDφ rfl rfl rfl HEq.rfl rfl hbN' hin' hθ1 hθ2 hout' hmom
  have hθ0 : (0:ℝ) < θ := by linarith
  have ho := CompactLocalCentres.isOpen_ambientChart _
    (CompactLocalCentres.isOpen_chart (n := d+1) (R := grid.coarse) (2*D.tests.τ))
  have hbP : 1 ≤ D.b^P := one_le_pow₀ hb1
  have hnine' : ∀ q ∈ chart (2*D.tests.τ), ∀ (J : Fin 9 → grid.Y) (u : Fin 9 → Amb (d+1)),
      (∀ k, ‖u k‖ ≤ 1) → |jet (D.output θ) q J u| ≤ 2 * C9 * D.b^P := by
    intro q hq J u hu
    have h := hnine q hq J u hu
    have hsm : ContDiffAt ℝ (9 : ℕ) (normalizedExtension (D.output θ))
        (fun z => (q z : Amb (d+1))) :=
      (hout.2.contDiffAt (ho.mem_nhds (CompactLocalCentres.ambientChart_coe _ q hq))).of_le
        (WithTop.coe_le_coe.mpr (le_top : ((9 : ℕ) : ℕ∞) ≤ ⊤))
    change |jet (fun V' => θ * D.output θ V') q J u| ≤ C9 * D.b^P at h
    rw [jet_const_mul θ _ q J u hsm, abs_mul, abs_of_pos hθ0] at h
    have h2 : (1/2 : ℝ) * |jet (D.output θ) q J u| ≤ C9 * D.b^P :=
      (mul_le_mul_of_nonneg_right hθ1 (abs_nonneg _)).trans h
    linarith
  have hK' : ∀ Y Z, |K' Y Z| ≤ 2*(2+B) * Real.exp (-rate * siteDist Y Z) := by
    intro Y Z
    set e := Real.exp (-rate * siteDist Y Z) with he
    have he0 : 0 < e := Real.exp_pos _
    have hpred : ∀ x Y, |grid.P D.φ D.incoming.K x Y| ≤
        B * Real.exp (-a * siteDist (grid.index x) Y) := by
      intro x Y
      have h := hin.2.2.2.1.2.2.2.2.2 x Y 0
      exact le_trans (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))) h
    have hSchur := abs_gridSchur_le grid D.φ hin.2.1.nonneg D.incoming.K hB.le
      (hra.trans (min_le_right _ _)) hpred Y Z
    have hdiff : |θ * K' Y Z - GridSchur grid D.φ D.incoming.K Y Z| ≤ e := by
      have h := hschur Y Z
      rw [← hDφ, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h
      refine h.trans (mul_le_of_le_one_left he0.le ?_)
      rw [div_le_one (by linarith)]
      exact hbC
    have htri : |θ * K' Y Z| ≤ e + (1+B) * e := by
      calc |θ * K' Y Z|
          = |(θ * K' Y Z - GridSchur grid D.φ D.incoming.K Y Z) +
              GridSchur grid D.φ D.incoming.K Y Z| := by rw [sub_add_cancel]
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add hdiff hSchur
    rw [abs_mul, abs_of_pos hθ0] at htri
    have h2 : (1/2 : ℝ) * |K' Y Z| ≤ e + (1+B) * e :=
      (mul_le_mul_of_nonneg_right hθ1 (abs_nonneg _)).trans htri
    linarith
  have hquadK : ∀ q q' : Config grid.Y (d+1), ∀ m, m ≤ 8 →
      ∀ (I : Fin m → grid.Y) (v : Fin m → Amb (d+1)), (∀ k, ‖v k‖ ≤ 1) → ∀ i l,
      (∀ y, siteDist y (I i) ≤ l → q y = q' y) →
      |jet (spinQuadratic (n := d+1) K') q I v - jet (spinQuadratic (n := d+1) K') q' I v| ≤
        Q * Real.exp (-(rate/2) * l) := by
    intro q q' m hm I v hv i l hag
    have h := hquad m grid.coarse K' (2*(2+B)) rate S (by linarith) hrate.le hK' q q' I v hv
      i l hag (hS grid.coarse (I i))
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    have hle : Cq m ≤ Cm :=
      Finset.single_le_sum (fun k _ => hCq k) (Finset.mem_range.mpr (by omega))
    have hS0 : 0 ≤ S := by linarith
    rw [hQ]
    gcongr
  have hfinal := agreement_of_locality (D.output θ) K' (rate := rate) (crate := crate)
    (X := K*(1+M')) (Mx := Mx) (Q := Q) (A := 2 * C9 * D.b^P) hτ hτ1 hrate
    (hra.trans (min_le_left _ _)) hKM hMx0.le hQ0
    (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
    hout.2 (fun q m => contDiffAt_quadratic K' q m) hquadK
    (fun q hq m hm1 hm8 I v hv => (hsize q hq m hm1 hm8 I v hv).trans
      (mul_le_mul_of_nonneg_right (hMle m hm1 hm8) (Real.exp_nonneg _)))
    hlocD hnine' V V' hV hV' m hm1 hm8 I v hv i l hagree
  refine hfinal.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
  split_ifs
  · have hs1 : 1 ≤ Real.sqrt (1+M') := by
      rw [Real.one_le_sqrt]
      linarith
    have he : K*(1+M') * (2*Mx+Q) = (K*(2*Mx+Q)) * (1+M') := by ring
    rw [he, Real.sqrt_mul (mul_nonneg hK.le (by linarith))]
    have h1 : Q ≤ Q * Real.sqrt (1+M') := le_mul_of_one_le_right hQ0 hs1
    rw [add_mul, add_mul, one_mul]
    linarith [Real.sqrt_nonneg (1+M')]
  · have h1 : 2048*(K*(1+M'))/D.tests.τ ≤ 2048*(K*(1+M'))/D.tests.τ * D.b^P :=
      le_mul_of_one_le_right (div_nonneg (by linarith) hτ.le) hbP
    have h2 : Q ≤ Q * D.b^P := le_mul_of_one_le_right hQ0 hbP
    have h3 : 2*Mx ≤ 2*Mx * D.b^P := le_mul_of_one_le_right (by linarith) hbP
    have h4 : 2048*(K*(1+M'))/D.tests.τ + 128*(2 * C9 * D.b^P) + Q + 2*Mx =
        2048*(K*(1+M'))/D.tests.τ + 256*C9*D.b^P + Q + 2*Mx := by ring
    rw [h4, add_mul, add_mul, add_mul]
    linarith

end SigmaModel.RegularAgreement
