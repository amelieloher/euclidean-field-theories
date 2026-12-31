module

public import YMFlow.M456.Proofs.CgmMatrix.RPart
public import YMFlow.Lib.Taylor.Taylor26

/-!
# c.matrix, helper: the omitted terms `S_m - S̄_m`, and the sum `S̄_m = 𝓡 + Σ β^{1-h} W_h`

The rows of the second derivative of `y ↦ f(e^y V)` from the coefficients `grpCoef`; `y ↦ S_m(e^y V)` is
`C²`; `S̄_m(exp A)` is `𝓡(β^{1/2}A) + Σ_h β^{1-h} w_h(A)`.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.CgmMatrix

open YMFlow Filter Topology
open scoped ENNReal

variable {N : ℕ} {L : ℕ+}

/-- The fields on all links, as fields. -/
def extU (L : ℕ+) : (↥(Finset.univ : Finset (Link (Torus L))) → Lie N) →L[ℝ] Field (Torus L) (Lie N) :=
  ContinuousLinearMap.pi fun e => ContinuousLinearMap.proj ⟨e, Finset.mem_univ e⟩

theorem chart_univ (f : Field (Torus L) (SU N) → ℝ) (V : Field (Torus L) (SU N)) :
    chart f Finset.univ V = (fun y : Field (Torus L) (Lie N) => f (expMul y V)) ∘ extU L := by
  funext x
  unfold chart
  simp only [Function.comp]
  congr 2
  funext e
  simp [extendZero, extU]

theorem derivX_univ {f : Field (Torus L) (SU N) → ℝ} {V : Field (Torus L) (SU N)}
    (hf : ContDiffAt ℝ 2 (fun y : Field (Torus L) (Lie N) => f (expMul y V)) 0)
    (m : Fin 2 → (↥(Finset.univ : Finset (Link (Torus L))) → Lie N)) :
    derivX f Finset.univ V 2 m =
      iteratedFDeriv ℝ 2 (fun y : Field (Torus L) (Lie N) => f (expMul y V)) 0 (fun i => extU L (m i)) := by
  unfold derivX
  have h0 : ContDiffAt ℝ (2 : ℕ) (fun y : Field (Torus L) (Lie N) => f (expMul y V)) (extU L 0) := by
    rw [map_zero]; exact hf
  rw [chart_univ, YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at (extU L) h0 le_rfl, map_zero]
  rfl

theorem extU_single (p : ↥(Finset.univ : Finset (Link (Torus L)))) (Y : Lie N) :
    extU L (Pi.single p Y) = atLink p.1 Y := by
  funext e
  by_cases h : e = p.1
  · subst h
    simp [extU, atLink]
  · have h' : (⟨e, Finset.mem_univ e⟩ : ↥(Finset.univ : Finset (Link (Torus L)))) ≠ p :=
      fun h2 => h (congrArg Subtype.val h2)
    simp [extU, atLink, h, h']

/-- **The weighted rows of `D²[y ↦ f(e^y V)](0)`** from the coefficients `grpCoef`. -/
theorem grp_row {f : Field (Torus L) (SU N) → ℝ} {V : Field (Torus L) (SU N)}
    (hf : ContDiffAt ℝ 2 (fun y : Field (Torus L) (Lie N) => f (expMul y V)) 0) (e : Link (Torus L))
    {D M : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M)
    (h : ∑' es : Fin 1 → Link (Torus L),
      ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (1 + 1) → Link (Torus L)) : ℝ)) ^ D) *
        YMFlow.M2.grpCoef f Finset.univ V (Fin.cons e es : Fin (1 + 1) → Link (Torus L)) ≤ ENNReal.ofReal M)
    (a b : LieIdx N) : ∑ f', (1 + (ldist e f' : ℝ)) ^ D *
      |iteratedFDeriv ℝ 2 (fun y : Field (Torus L) (Lie N) => f (expMul y V)) 0
        ![atLink e (lieBasis N a), atLink f' (lieBasis N b)]| ≤ M := by
  set Φ : (Fin 1 → Link (Torus L)) → ℝ≥0∞ := fun es =>
    ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (1 + 1) → Link (Torus L)) : ℝ)) ^ D) *
        YMFlow.M2.grpCoef f Finset.univ V (Fin.cons e es : Fin (1 + 1) → Link (Torus L)) with hΦ
  have hterm : ∀ f' : Link (Torus L), ENNReal.ofReal ((1 + (ldist e f' : ℝ)) ^ D *
      |iteratedFDeriv ℝ 2 (fun y : Field (Torus L) (Lie N) => f (expMul y V)) 0
        ![atLink e (lieBasis N a), atLink f' (lieBasis N b)]|) ≤ Φ fun _ => f' := by
    intro f'
    rw [ENNReal.ofReal_mul (zero_le_one.trans (one_le_weight _ hD)), ← Real.enorm_eq_ofReal_abs]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (weight_mono ?_ hD)) ?_
    · exact Finset.le_sup (f := fun st : Fin (1 + 1) × Fin (1 + 1) =>
        ldist ((Fin.cons e (fun _ => f') : Fin (1 + 1) → Link (Torus L)) st.1)
          ((Fin.cons e (fun _ => f') : Fin (1 + 1) → Link (Torus L)) st.2)) (Finset.mem_univ (0, 1))
    · unfold YMFlow.M2.grpCoef
      refine le_iSup_of_le (fun _ => Finset.mem_univ _) (le_iSup_of_le ![lieBasis N a, lieBasis N b]
        (le_iSup_of_le (fun i => ?_) ?_))
      · fin_cases i
        · exact ((lieBasis N).orthonormal.1 a).le
        · exact ((lieBasis N).orthonormal.1 b).le
      · rw [enorm_eq_nnnorm]
        have h2 := derivX_univ hf fun i : Fin 2 => Pi.single
          (⟨(Fin.cons e (fun _ => f') : Fin (1 + 1) → Link (Torus L)) i, Finset.mem_univ _⟩ :
            ↥(Finset.univ : Finset (Link (Torus L)))) ((![lieBasis N a, lieBasis N b] : Fin 2 → Lie N) i)
        refine le_of_eq (Eq.symm ?_)
        rw [h2]
        congr 3
        funext i
        rw [extU_single]
        fin_cases i <;> rfl
  have hinj : Function.Injective fun f' : Link (Torus L) => (fun _ : Fin 1 => f') :=
    fun f' g h => congrFun h 0
  have hsum : ∑ f', ENNReal.ofReal ((1 + (ldist e f' : ℝ)) ^ D *
      |iteratedFDeriv ℝ 2 (fun y : Field (Torus L) (Lie N) => f (expMul y V)) 0
        ![atLink e (lieBasis N a), atLink f' (lieBasis N b)]|) ≤ ENNReal.ofReal M := by
    refine (Finset.sum_le_sum fun f' _ => hterm f').trans ?_
    rw [← tsum_fintype (L := .unconditional _)]
    exact (ENNReal.tsum_comp_le_tsum_of_injective hinj Φ).trans h
  rw [← ENNReal.ofReal_sum_of_nonneg fun f _ => mul_nonneg (zero_le_one.trans (one_le_weight _ hD))
    (abs_nonneg _)] at hsum
  exact (ENNReal.ofReal_le_ofReal_iff hM).1 hsum

/-- A function of finitely many links in the coordinates at `V`. -/
theorem smooth_comp_expMul {f : Field (Torus L) (SU N) → ℝ} {X : Finset (Link (Torus L))}
    (hdep : DependsOn f (X : Set (Link (Torus L)))) {n : ℕ} (hk : IsCk n f X) (V : Field (Torus L) (SU N)) :
    ContDiffAt ℝ n (fun y : Field (Torus L) (Lie N) => f (expMul y V)) 0 := by
  have e1 : (fun y : Field (Torus L) (Lie N) => f (expMul y V)) =
      chart f X V ∘ YMFlow.Lib.Taylor.restrX X := by
    funext y
    refine hdep _ _ fun e he => ?_
    have he' : e ∈ X := Finset.mem_coe.1 he
    simp [expMul, extendZero, he', YMFlow.Lib.Taylor.restrX]
  rw [e1]
  have h0 : ContDiffAt ℝ n (chart f X V) (YMFlow.Lib.Taylor.restrX X (0 : Field (Torus L) (Lie N))) := by
    rw [map_zero]; exact hk V
  exact h0.comp 0 (YMFlow.Lib.Taylor.restrX X).contDiff.contDiffAt

theorem W_smooth {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (V : Field (Torus L) (SU N)) :
    ContDiffAt ℝ 2 (fun y : Field (Torus L) (Lie N) => W.onTorus (expMul y V)) 0 := by
  have h := smooth_comp_expMul (f := torusSum W.a (L := L)) (X := Finset.univ) (n := 2)
    (fun U U' h => by rw [show U = U' from funext fun e => h e (by simp)])
    (fun V => (YMFlow.Lib.Torus.isCk_torusSum W V).of_le (WithTop.coe_le_coe.2 (by exact le_top))) V
  have e : (fun y : Field (Torus L) (Lie N) => W.onTorus (expMul y V)) =
      fun y => torusSum W.a (L := L) (expMul y V) := funext fun y => LocalTerms.onTorus_eq_torusSum W _
  rw [e]
  exact h

variable {ε : ℝ} {K : Construction N ε}

theorem S_smooth (F : Flow K) (m : ℕ) (hm : F.Def m) (V : Field (Torus (F.side m)) (SU N)) :
    ContDiffAt ℝ 2 (fun y : Field (Torus (F.side m)) (Lie N) => F.S m hm (expMul y V)) 0 := by
  have e : (fun y : Field (Torus (F.side m)) (Lie N) => F.S m hm (expMul y V)) = fun y =>
      F.βs m * ((F.adm m hm).W.onTorus (expMul y V) - (F.adm m hm).W.onTorus 1) +
        ∑ X, (F.adm m hm).E X (expMul y V) := rfl
  rw [e]
  refine (contDiffAt_const.mul ((W_smooth _ V).sub contDiffAt_const)).add (ContDiffAt.sum fun X _ => ?_)
  exact (smooth_comp_expMul (n := 6) ((F.adm m hm).E_dep X) ((F.adm m hm).E_smooth X) V).of_le (by norm_num)

/-- `S̄_m(exp A) = 𝓡(β^{1/2}A) + Σ_h β^{1-h} w_h(A)`. -/
theorem Sbar_eq {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} (F : Flow K) (m : ℕ) (hm : F.Def m)
    (W : Fin (q + 1) → LocalAction N c Cj) (A : Field (Torus (F.side m)) (Lie N)) :
    F.Sbar m hm (expField A) = remainderR F m hm W (F.βs m ^ (1 / 2 : ℝ) • A) +
      ∑ h : Fin (q + 1), F.βs m ^ ((1 : ℝ) - h) * (W h).onTorus (expField A) := by
  have hβ : 0 < F.βs m := by linarith [(F.adm m hm).three_le]
  have hs : F.βs m ^ (-(1 : ℝ) / 2) • F.βs m ^ (1 / 2 : ℝ) • A = A := by
    rw [smul_smul, ← Real.rpow_add hβ, show -(1 : ℝ) / 2 + 1 / 2 = 0 by ring, Real.rpow_zero, one_smul]
  unfold remainderR
  rw [hs]
  ring

/-- The scaled remainder: its first two derivatives. -/
theorem scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ} (t : ℝ) (x : E)
    (hG : ContDiffAt ℝ 2 G (t • x)) : ContDiffAt ℝ 2 (fun y => G (t • y)) x ∧
      (∀ v, fderiv ℝ (fun y => G (t • y)) x v = t * fderiv ℝ G (t • x) v) ∧
      ∀ v w, iteratedFDeriv ℝ 2 (fun y => G (t • y)) x ![v, w] =
        t ^ 2 * iteratedFDeriv ℝ 2 G (t • x) ![v, w] := by
  let J : E →L[ℝ] E := t • ContinuousLinearMap.id ℝ E
  have hJ : ∀ y, J y = t • y := fun y => by simp [J]
  have e : (fun y => G (t • y)) = G ∘ J := by funext y; simp [hJ]
  have hG' : ContDiffAt ℝ (2 : ℕ) G (J x) := by rw [hJ]; exact hG
  refine ⟨?_, fun v => ?_, fun v w => ?_⟩
  · rw [e]; exact hG'.comp x J.contDiff.contDiffAt
  · rw [e, ((hG'.differentiableAt (by norm_num)).hasFDerivAt.comp x J.hasFDerivAt).fderiv]
    simp [hJ]
  · rw [e, YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at J hG' le_rfl,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have h := (iteratedFDeriv ℝ 2 G (J x)).map_smul_univ (fun _ => t) ![v, w]
    rw [Fin.prod_univ_two, smul_eq_mul, ← sq, hJ] at h
    rw [hJ, ← h]
    congr 1

end YMFlow.M456.Proofs.CgmMatrix
