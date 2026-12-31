module

public import YMFlow.M1.Proofs.Kcompare.Wpart
public import YMFlow.M1.Statements.Energy

/-!
# Kcompare, helper: the second derivative of `B' ↦ (H_{m+1} - S_{m+1})(V(B'))` (Step 3(a))

`G = H_{m+1} - S_{m+1}` is gauge invariant (Statement 2.15(b), (d.admissible)) and `C⁶` (Statement
5.10). Statement 6.4(e) bounds the second derivative of `B' ↦ G(ι(exp(λB')))` at `B` by
`C λ² Σ_{i ≤ 2} ‖D^i_X G(ι(exp(λB)))‖`; if `ι(exp(λB)) = gV` the norms are those at `V` (gauge
invariance), and these are bounded by the coordinate derivatives of Statement 5.10 at `V`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `H_m - S_m` is gauge invariant. -/
theorem gaugeInv_gap (hB : Hinv.PartB N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m) :
    GaugeInv (SmoothEnergy.gap F m hm) := by
  intro g U
  have h1 := (hB F m hm).2.2.1 g U
  have h2 := (F.adm m hm).W_inv.1 g U
  have h3 := (F.adm m hm).E_inv.1 g U
  simp only at h3
  simp only [SmoothEnergy.gap, Flow.S, Flow.Wt, Flow.Em, h1, h2, h3]

/-- The coordinate derivative of Statement 5.10 at the level `m + 1`. -/
def coordD (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (i : ℕ)
    (es : Fin i → Link (Torus (F.side (m + 1)))) (as : Fin i → LieIdx N)
    (V : Field (Torus (F.side (m + 1))) (SU N)) : ℝ :=
  iteratedFDeriv ℝ i (fun A : Field (Torus (F.side (m + 1))) (Lie N) =>
    SmoothEnergy.gap F (m + 1) hm1 (expMul A V)) 0 (fun k => atLink (es k) (lieBasis N (as k)))

/-- The sum of the absolute values of the coordinate derivatives of orders one and two at the links
`e₁, e₂`. -/
def coordSum (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (e₁ e₂ : Link (Torus (F.side (m + 1))))
    (V : Field (Torus (F.side (m + 1))) (SU N)) : ℝ :=
  ∑ i ∈ Finset.Icc 1 2, ∑ t : Fin i → (Finset.univ.image ![e₁, e₂]) × LieIdx N,
    |coordD F m hm1 i (fun k => (t k).1.1) (fun k => (t k).2) V|

/-- **Step 3(a)**. -/
theorem gap_part (hE : Data.PartE N) : ∃ CE : ℝ, ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)),
    IsCk 6 (SmoothEnergy.gap F (m + 1) hm1) Finset.univ →
    GaugeInv (SmoothEnergy.gap F (m + 1) hm1) →
    ∀ (P : Link (Torus (F.side (m + 1))) → Prop) [DecidablePred P]
    (W : Field (Torus (F.side (m + 1))) (SU N)) (e₁ e₂ : Link (Torus (F.side (m + 1)))),
    P e₁ → P e₂ → ∀ X₁ X₂ : Lie N, ‖X₁‖ ≤ 1 → ‖X₂‖ ≤ 1 → ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
    ∀ (B : Field (Torus (F.side (m + 1))) (Lie N)) (V : Field (Torus (F.side (m + 1))) (SU N))
      (g : Gauge (Torus (F.side (m + 1))) N), iotaV P W (expField (lam • B)) = gaugeAct g V →
      ContDiffAt ℝ 2 (fun t : Fin 2 → ℝ => SmoothEnergy.gap F (m + 1) hm1 (iotaV P W
        (expField (lam • (B + ∑ i, t i • atLink (![e₁, e₂] i) (![X₁, X₂] i)))))) 0 ∧
      |dirDeriv (fun B' => SmoothEnergy.gap F (m + 1) hm1 (iotaV P W (expField (lam • B')))) B
        ![e₁, e₂] ![X₁, X₂]| ≤ CE * lam ^ 2 * coordSum F m hm1 e₁ e₂ V := by
  obtain ⟨CE, hCE⟩ := dataE_bound hE
  refine ⟨max CE 0, fun F m hm1 h6 hgi P _ W e₁ e₂ h1 h2 X₁ X₂ hX₁ hX₂ lam hl0 hl1 B V g hV => ?_⟩
  set G := SmoothEnergy.gap F (m + 1) hm1 with hG
  have hck : ∀ i : ℕ, i ≤ 6 → IsCk ((i : ℕ) : WithTop ℕ∞) G Finset.univ := fun i hi U =>
    (h6 U).of_le (by exact_mod_cast hi)
  obtain ⟨hc, hb⟩ := hCE G (hck 2 (by norm_num)) P W e₁ e₂ h1 h2 X₁ X₂ hX₁ hX₂ lam hl0 hl1 B
  refine ⟨hc, hb.trans ?_⟩
  rw [hV]
  have hs : 0 ≤ ∑ i ∈ Finset.Icc 1 2, ‖derivX G (Finset.univ.image ![e₁, e₂])
      (gaugeAct g V) i‖ := Finset.sum_nonneg fun i _ =>
      norm_nonneg (derivX G (Finset.univ.image ![e₁, e₂]) (gaugeAct g V) i)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left CE 0) (sq_nonneg _))
    hs).trans ?_
  have hCE0 : 0 ≤ max CE 0 := le_max_right _ _
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCE0 (sq_nonneg _))
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨_, hi2⟩ := Finset.mem_Icc.1 hi
  refine (derivX_gauge_le G hgi g V _ i (chart_contDiffAt (hck i (by omega)) V _)).trans ?_
  exact derivX_le_coord (hck i (by omega)) V _

end YMFlow.M1.Kcompare
