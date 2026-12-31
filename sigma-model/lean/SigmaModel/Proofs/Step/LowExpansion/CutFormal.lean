module

public import SigmaModel.Proofs.Step.LowExpansion.DisplacementTail
public import SigmaModel.Proofs.Step.LowExpansion.OriginMass
public import SigmaModel.Proofs.Step.FormalBounds.Assembly

/-! Finite displacement truncation of the formal numerator and its coefficient error
(L2057–L2060). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

open Classical FormalContraction FormalBoundsEstimates

noncomputable def cutFormal (I : FormalInput Lattice Lattice) (T : ℝ) :
    FormalInput Lattice Lattice := { I with poly := cutPoly I.poly T }

theorem cutFormal_stencils (I : FormalInput Lattice Lattice) (T : ℝ)
    (h : FiniteFieldStencils I) : FiniteFieldStencils (cutFormal I T) :=
  ⟨h.rows,h.rows',h.full,h.fullT,h.cov,h.isoM,h.isoMT,h.isoN,h.isoNT,h.avg,h.prec,h.precT⟩

theorem cutFormal_fieldMass (I : FormalInput Lattice Lattice) (T : ℝ)
    (h : FormalInput.FieldMass I) : FormalInput.FieldMass (cutFormal I T) :=
  ⟨h.rows,h.rows',h.avg⟩

theorem cutFormal_mass (I : FormalInput Lattice Lattice) (T R : ℝ)
    (h : StencilMass I R) : StencilMass (cutFormal I T) R :=
  ⟨h.rows,h.rows',h.full,h.fullT,h.cov,h.isoM,h.isoMT,h.isoN,h.isoNT,h.avg,h.prec,h.precT⟩

theorem cutFormal_origin (I : FormalInput Lattice Lattice) (T : ℝ)
    (hg : I.grid.IsLawful) (hf : I.fine = Periods.plane) (hc : I.coarse = Periods.plane) :
    OriginStencils (cutFormal I T) :=
  ⟨site_weight_finite I hg hf hc,row_weight_finite I hg hf hc,bond_weight_finite I,
    normal_weight_finite I,fun p _ => cutPoly_finite I.poly T p.1 p.2⟩

theorem cutPoly_box {A : PolyCoef} {σ : ℕ × ℕ → ℝ} {B : ℝ} (T : ℝ)
    (h : InBox σ (fun _ => B) A) : InBox σ (fun _ => B) (cutPoly A T) := by
  intro p hp S
  refine (Finset.sum_le_sum (f := fun r => |cutPoly A T p.1 p.2 r| * pairWeight (σ p) r)
    (g := fun r => |A p.1 p.2 r| * pairWeight (σ p) r) ?_).trans (h p hp S)
  intro r _
  apply mul_le_mul_of_nonneg_right _ (weight_nonneg _ _)
  unfold cutPoly
  split <;> simp

/-- One rate and one prefactor suffice for all five displacement families. -/
theorem cutPoly_box_difference (σ : ℕ × ℕ → ℝ) (hσ : ∀ p, 0 < σ p) :
    ∃ C d : ℝ, 1 ≤ C ∧ 0 < d ∧ ∀ A B T, 0 ≤ B → 0 ≤ T →
      InBox σ (fun _ => B) A →
      InBox (fun p => σ p/2) (fun _ => C * Real.exp (-d*T) * B) (A-cutPoly A T) := by
  let c (p : ℕ × ℕ) : ℝ := 1+2*polyWeight (σ p/2) (1,0)^2
  have hne : polyOrders.Nonempty := by decide
  let C := max 1 (polyOrders.sup' hne c)
  let d := polyOrders.inf' hne (fun p => σ p/2)
  have hd : 0 < d := by
    rw [Finset.lt_inf'_iff]
    exact fun p _ => by positivity [hσ p]
  refine ⟨C,d,le_max_left _ _,hd,?_⟩
  intro A B T hB hT hbox p hp
  have hC : c p ≤ C := (Finset.le_sup' c hp).trans (le_max_right _ _)
  have hd' : d ≤ σ p/2 := Finset.inf'_le _ hp
  have h := cutPoly_difference (T := T) (hσ p).le (hbox p hp)
  apply bound_mono h
  apply mul_le_mul_of_nonneg_right _ hB
  exact mul_le_mul hC (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hd' hT]))
    (Real.exp_nonneg _) (zero_le_one.trans (le_max_left _ _))

private theorem smallOn_self_sub (g : StepGrid) (c N : ℝ) (hN : 0 ≤ N)
    (O : StepOps Lattice Lattice) : (O.sub O).SmallOn g Periods.plane Periods.plane c N := by
  constructor <;> constructor <;> intro x <;> simp [StepOps.sub,hN]

theorem cutFormal_coefficient_bound (n L : ℕ) (c₀ c B : ℝ)
    (σ : ℕ × ℕ → ℝ) (hc : 0 < c) (hB : 0 ≤ B) (hσ : ∀ p, 0 < σ p) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ I : FormalInput Lattice Lattice,
      I.n = n → I.c₀ = c₀ → I.grid.IsLawful → I.grid.side = L →
      I.sym.Nonempty → I.fine = Periods.plane → I.coarse = Periods.plane →
      I.ops.SmallOn I.grid Periods.plane Periods.plane c B →
      InBox σ (fun _ => B) I.poly → ∀ T ≥ 0, ∀ Y j, j ≤ 7 →
      (PowerSeries.coeff j (I.exponentAt Y - (cutFormal I T).exponentAt Y)).NormLe
        (fun _ => 1) (C * Real.exp (-d*T)) := by
  obtain ⟨K,d,hK,hd,hcut⟩ := cutPoly_box_difference σ hσ
  let σ' : ℕ × ℕ → ℝ := fun p => σ p/2
  obtain ⟨r,F,hr,hF,hformal⟩ := FormalBounds.proof n L c₀ c B σ' hc
    (fun p => by dsimp [σ']; positivity [hσ p])
  refine ⟨F*K*(B+1),d,by positivity,hd,?_⟩
  -- The prefactor pays for the old coefficient norm, including the compensation.
  intro I hn h₀ hg hl hs hf hco hsmall hbox T hT Y j hj
  have hbox' : InBox σ' (fun _ => B) I.poly :=
    fun p hp => bound_rate_mono (hbox p hp) (by dsimp [σ']; linarith [hσ p])
  have hcut' := hcut I.poly B T hB hT hbox
  let t := K * Real.exp (-d*T) * B
  have ht : 0 ≤ t := by dsimp [t]; positivity
  obtain ⟨_,_,hcompare⟩ := hformal I.grid I.sym hg hl hs Lattice Lattice
    Periods.plane Periods.plane (plane_coarse I.grid) I.ops I.poly hsmall hbox'
  have hb := (hcompare I.ops (cutPoly I.poly T) t ht hsmall (cutPoly_box T hbox')
    (smallOn_self_sub I.grid c t ht I.ops) hcut' Y).1 j hj
  have hweight : ∀ a, (1:ℝ) ≤ anchorWeight I.grid Periods.plane Periods.plane r Y a := by
    intro a
    cases a with
    | pole => rfl
    | out z => exact Real.one_le_exp (mul_nonneg hr.le (plane_dist_nonneg _ _))
    | noise x => exact Real.one_le_exp (mul_nonneg hr.le (plane_dist_nonneg _ _))
  have hb' := Tools.normLe_weight_mono hb (fun _ => zero_le_one) hweight
  have he : (⟨n,I.grid,Periods.plane,Periods.plane,I.ops,c₀,I.sym,I.poly⟩ :
      FormalInput Lattice Lattice) = I := by
    cases I
    simp_all
  have he' : (⟨n,I.grid,Periods.plane,Periods.plane,I.ops,c₀,I.sym,cutPoly I.poly T⟩ :
      FormalInput Lattice Lattice) = cutFormal I T := by
    cases I
    simp_all [cutFormal]
  rw [he,he'] at hb'
  have ha : 0 ≤ F*K*Real.exp (-d*T) :=
    mul_nonneg (mul_nonneg hF.le (zero_le_one.trans hK)) (Real.exp_nonneg _)
  exact norm_mono hb' (by dsimp [t]; nlinarith only [ha])

end SigmaModel.LowExpansionAux
