module

public import SigmaModel.Proofs.Spin.ActionExpansion.ChartAction
public import SigmaModel.Proofs.Spin.ActionExpansion.AreaExpansion
public import SigmaModel.Proofs.Spin.ActionExpansion.SmoothBound
public import SigmaModel.Proofs.Spin.ActionExpansion.Scales
public import SigmaModel.Statements.Spin.Expansion

/-!
# Uniform error of the chart action for SpinActionExpansion

L3472–L3477 sum the first-derivative estimates for the six contributions.
The local coefficient constants are chosen before the strength.
-/

public section

namespace SigmaModel.SpinActionExpansion

noncomputable section

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H] {n : ℕ}

theorem chartAction_bound (n : ℕ) {grid : StepGrid} {A : ℕ → ℝ} (hgrid : grid.IsRegular A)
    (F : FormClass) (rates : ℕ → ℕ → ℝ) (Bcoef A₀ : ℝ) (d : ℕ)
    (hBC : 0 < Bcoef) (hA₀ : 0 < A₀) (η : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hηF : 4*η ≤ F.rate) (hηr₁ : 8*η ≤ rates 1 1) (hηr₂ : 8*η ≤ rates 1 2)
    (Btail : ℝ) (hBtail : 0 < Btail) :
    ∃ δ C B : ℝ, 0 < δ ∧ 0 < C ∧ 0 < B ∧
      ∀ {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
      (T : Periods G) (U : Periods H), T.IsCoarse grid U →
      ∀ (e : Sph n) (K : StepRules) (i : ℕ) (κ : Lattice → ℝ) (σ : ℝ),
      IsForm F κ → CoefBound (K.poly i) rates Bcoef → 1 ≤ σ →
      (∑ r ∈ spinActionSites σ, spinActionKernel σ κ r) = 0 →
      ∀ f : (spinActionPatch σ 0 → Amb n) → ℝ,
      ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f →
      ∃ (a₂ : (Fin 2 → (G × Fin n) ⊕ (H × Fin n)) → ℝ)
        (a₄ : (Fin 4 → (G × Fin n) ⊕ (H × Fin n)) → ℝ),
        (∀ o, spinWickIncident (fun j k => T.dist (jointSite grid T U j)
          (jointSite grid T U k)) η o a₂ +
          spinWickIncident (fun j k => T.dist (jointSite grid T U j)
            (jointSite grid T U k)) η o a₄ ≤ B) ∧
        ∀ g : ℝ, 0 < g → g ≤ 1 → 2 * g * σ ^ 20 ≤ 1 / 64 →
          g ^ 2 * ((1 + Real.sqrt n) ^ 2 * σ ^ 18) ^ 2 < δ →
          (∀ x, ∑ y, |foldKernel T.lift T.proj (convKer (spinActionKernel σ κ)) x y -
            foldKernel T.lift T.proj (convKer κ) x y| ≤ Btail * g ^ 4) →
          (∀ (w : LocWord (spinActionPatch σ 0) n) (q : Config (spinActionPatch σ 0) n),
            w.IsUnit → w.length ≤ 4 →
            g ^ w.length * |Bg.rotWord w f (Bg.ambientConfig q)| ≤ A₀ * g ^ 6 * σ ^ d) →
          ∀ Z, ‖Z‖ ≤ σ ^ 18 →
            ErrorLe (fun v => chartAction grid T U e K i κ σ g f v -
              g ^ 2 * (spinWickEval a₂ v + spinWickEval a₄ v)) Z
              (((Fintype.card G : ℝ) + Fintype.card H) * C * g ^ 4 * σ ^ (d + 128)) := by
  obtain ⟨dK,CK,BK,hdK,hCK,hBK,HK⟩ := kinetic_expansion n F
  obtain ⟨dP,CP,BP,hdP,hCP,hBP,HP⟩ := polynomial_expansion n
  obtain ⟨dO,CO,BO,hdO,hCO,hBO,HO⟩ := observation_expansion n hgrid
  obtain ⟨dA,CA,BA,hdA,hCA,hBA,HA⟩ := area_expansion n
  obtain ⟨CR,hCR,HR⟩ := smooth_fold_error n
  let M := 1 + Real.sqrt n
  let δ := min dK (min dP (min dO dA))
  let C := CK + CP * Bcoef + CO + CA + 3 * Btail * M ^ 2 + CR * A₀
  let B := BK + 2 * BP * Bcoef + BO + BA
  refine ⟨δ,C,B,by dsimp [δ]; positivity,by dsimp [C]; positivity,
    by dsimp [B]; positivity,?_⟩
  intro G H _ _ _ _ T U hTU e K i κ σ hκ hpoly hσ hmass f hf
  let dist := fun j k : (G × Fin n) ⊕ (H × Fin n) =>
    T.dist (jointSite grid T U j) (jointSite grid T U k)
  obtain ⟨k,hk,hK⟩ := HK T κ hκ σ (zero_le_one.trans hσ) hmass e
  obtain ⟨p₂,p₄,hp,hP⟩ := HP T e K i σ hBC hpoly η hη.le hη₁ hηr₁ hηr₂
  obtain ⟨o,ho,hO⟩ := HO T U hTU e
  obtain ⟨a,ha,hA⟩ := HA (G := G) (H := H) e
  let k' := transportCoefficients (Sum.inl : G × Fin n → (G × Fin n) ⊕ (H × Fin n)) k
  let p₂' := transportCoefficients (Sum.inl : G × Fin n → (G × Fin n) ⊕ (H × Fin n)) p₂
  let p₄' := transportCoefficients (Sum.inl : G × Fin n → (G × Fin n) ⊕ (H × Fin n)) p₄
  let a₂ := fun v => p₂' v + a v
  let a₄ := fun v => k' v + p₄' v + o v
  have hdiag (x : G) (i j : Fin n) : dist (.inl (x,i)) (.inl (x,j)) ≤ 0 := by
    change T.dist x x ≤ 0
    exact (dist_le_lift T (x := x) (y := x) (z := 0) (by simp)).trans_eq (by simp [euclNorm])
  refine ⟨a₂,a₄,?_,?_⟩
  · intro x
    have hk' := incident_inl_le dist η k hBK.le (fun i => hk η i hη.le hηF) x
    have hp₂₀ (i : G × Fin n) : 0 ≤ spinWickIncident (fun j k => T.dist j.1 k.1)
        η i p₂ := by unfold spinWickIncident; positivity
    have hp₄₀ (i : G × Fin n) : 0 ≤ spinWickIncident (fun j k => T.dist j.1 k.1)
        η i p₄ := by unfold spinWickIncident; positivity
    have hp₂' := incident_inl_le dist η p₂ (mul_nonneg hBP.le hBC.le)
      (fun i => (le_add_of_nonneg_right (hp₄₀ i)).trans (hp i)) x
    have hp₄' := incident_inl_le dist η p₄ (mul_nonneg hBP.le hBC.le)
      (fun i => (le_add_of_nonneg_left (hp₂₀ i)).trans (hp i)) x
    have ha' := ha dist η x hη.le hdiag
    have ho' := ho η x hη.le hη₁
    have h₂ := incident_add dist η x p₂' a
    have h₄ := incident_add dist η x (fun v => k' v + p₄' v) o
    have h₄' := incident_add dist η x k' p₄'
    change spinWickIncident dist η x a₂ + spinWickIncident dist η x a₄ ≤ B
    dsimp only [a₂,a₄,B]
    linarith only [h₂,h₄,h₄',hk',hp₂',hp₄',ha',ho']
  · intro g hg hg₁ hsmall hδ htail hword Z hZ
    let R := σ ^ 18
    have hR : 1 ≤ R := one_le_pow₀ hσ
    have hs : 0 < g ^ 2 := by positivity
    let P : ((G × Fin n) ⊕ (H × Fin n) → ℝ) →L[ℝ] (G × Fin n → ℝ) := fineArray
    have hPnorm : ‖P‖ ≤ 1 := fineArray_norm_le
    have hz : ‖P Z‖ ≤ R :=
      ((P.le_opNorm Z).trans (mul_le_of_le_one_left (norm_nonneg _) hPnorm)).trans hZ
    have hδK : δ ≤ dK := min_le_left _ _
    have hδP : δ ≤ dP := (min_le_right _ _).trans (min_le_left _ _)
    have hδO : δ ≤ dO := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδA : δ ≤ dA := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have jK := ErrorLe.comp P hPnorm
      (hK (g^2) R hs hR (hδ.trans_le hδK) _ hz)
    have jP := ErrorLe.comp P hPnorm
      (hP (g^2) R hs hR (hδ.trans_le hδP) _ hz)
    have jO := hO (g^2) R hs hR (hδ.trans_le hδO) Z hZ
    have jA := hA (g^2) R hs hR (hδ.trans_le hδA) Z hZ
    have hL : ‖tangentFieldCLM (J := G) e‖ ≤ M :=
      (tangentFieldCLM_norm_le _).trans (by dsimp [M]; linarith)
    have jT := ErrorLe.comp P hPnorm
      (kinetic_tail_bound (tangentFieldCLM e)
        (fun x y => foldKernel T.lift T.proj (convKer (spinActionKernel σ κ)) x y -
          foldKernel T.lift T.proj (convKer κ) x y) (P Z)
        (A := Btail * g^4) (M := M) (R := R) (by positivity) (by dsimp [M]; positivity)
        hR hL hz htail)
    have jR := ErrorLe.comp P hPnorm
      (HR T e σ g (A₀*g^6*σ^d) hσ hg (by positivity) hsmall f hf hword (P Z))
    have hpow : R^6 ≤ σ^(d+128) := by
      dsimp [R]
      rw [← pow_mul]
      exact pow_le_pow_right₀ hσ (by omega)
    have hpow' : R^4 ≤ σ^(d+128) :=
      (pow_le_pow_right₀ hR (by decide : (4:ℕ) ≤ 6)).trans hpow
    have hpow'' : R^2 ≤ σ^(d+128) :=
      (pow_le_pow_right₀ hR (by decide : (2:ℕ) ≤ 6)).trans hpow
    have hnoise : g^6 ≤ g^4 := pow_le_pow_of_le_one hg.le hg₁ (by decide)
    let N := (Fintype.card G : ℝ) + Fintype.card H
    let S := σ ^ (d+128)
    have hKG : (Fintype.card G : ℝ) ≤ N := le_add_of_nonneg_right (by positivity)
    have hKH : (Fintype.card H : ℝ) ≤ N := le_add_of_nonneg_left (by positivity)
    have hK' : (Fintype.card G : ℝ) * (CK * (g^2)^2 * R^6) ≤ N * CK * g^4 * S := by
      calc
        _ = (Fintype.card G : ℝ) * CK * g^4 * R^6 := by ring
        _ ≤ _ := by dsimp [S]; gcongr
    have hP' : (Fintype.card G : ℝ) * (CP * (g^2)^2 * R^6) * Bcoef ≤
        N * (CP * Bcoef) * g^4 * S := by
      calc
        _ = (Fintype.card G : ℝ) * (CP * Bcoef) * g^4 * R^6 := by ring
        _ ≤ _ := by dsimp [S]; gcongr
    have hO' : (Fintype.card H : ℝ) * (CO * (g^2)^2 * R^6) ≤ N * CO * g^4 * S := by
      calc
        _ = (Fintype.card H : ℝ) * CO * g^4 * R^6 := by ring
        _ ≤ _ := by dsimp [S]; gcongr
    have hA' : (Fintype.card G : ℝ) * (CA * (g^2)^2 * R^4) ≤ N * CA * g^4 * S := by
      calc
        _ = (Fintype.card G : ℝ) * CA * g^4 * R^4 := by ring
        _ ≤ _ := by dsimp [S]; gcongr
    have hT' : 3 * (Fintype.card G : ℝ) * (Btail * g^4) * M^2 * R^2 ≤
        N * (3 * Btail * M^2) * g^4 * S := by
      calc
        _ = (Fintype.card G : ℝ) * (3 * Btail * M^2) * g^4 * R^2 := by ring
        _ ≤ _ := by dsimp [S]; gcongr
    have hR' : (Fintype.card G : ℝ) * CR * (A₀*g^6*σ^d) * σ^128 ≤
        N * (CR * A₀) * g^4 * S := by
      calc
        _ = (Fintype.card G : ℝ) * (CR * A₀) * g^6 * S := by
          dsimp [S]; rw [pow_add]; ring
        _ ≤ _ := by gcongr
    have j := (((((jK.mono hK').add (jT.mono hT')).add (jP.mono hP')).add
      (jO.mono hO')).add (jA.mono hA')).add (jR.mono hR')
    refine (j.mono (le_of_eq ?_)).congr (Filter.EventuallyEq.of_eq ?_)
    · change _ = N * C * g^4 * S
      dsimp [C]
      ring
    · funext v
      simp only [chartAction, kineticChart, kineticTail, observationChart, areaChart, smoothChart,
        a₂,a₄,k',p₂',p₄',eval_add,eval_transport, Function.comp_apply, P, fineArray_apply,
        jointFine]
      ring

end

end SigmaModel.SpinActionExpansion
