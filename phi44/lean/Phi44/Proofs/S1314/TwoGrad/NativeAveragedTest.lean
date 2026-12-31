module

public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.AveragedTestField
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional

/-!
# Round-trip estimate at native tuned levels

This packages the casts in line 5313 when the clipped test
is on the (j)-torus and is averaged at the (i)-torus.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

private theorem cast_native_grad (C : ObservationChain) {e n : ℕ} (h : e = n)
    (F : TorusField (C.extSide n) → ℂ) (V : TorusField (C.extSide n) → TorusSite (C.extSide n) → ℂ)
    (hF : IsWeakGrad (C.extLaw n) F V) :
    let F' (φ : TorusField (C.extSide e)) := F (castField (congrArg C.extSide h) φ)
    let V' (φ : TorusField (C.extSide e)) (x : TorusSite (C.extSide e)) :=
      V (castField (congrArg C.extSide h) φ) (castSite (congrArg C.extSide h) x)
    IsWeakGrad (C.extLaw e) F' V' ∧ sqNormField (C.extLaw e) V' = sqNormField (C.extLaw n) V := by
  subst n
  exact ⟨hF,rfl⟩

private theorem cast_native_energy (C : ObservationChain) {e n : ℕ} (h : e = n)
    (H : TorusField (C.extSide n) → ℝ) (hμ : C.extLaw n = gibbsLaw H)
    (hH : Continuous H) (hD : HasGibbsDensity H) :
    let H' (φ : TorusField (C.extSide e)) := H (castField (congrArg C.extSide h) φ)
    C.extLaw e = gibbsLaw H' ∧ Continuous H' ∧ HasGibbsDensity H' := by
  subst n
  exact ⟨hμ,hH,hD⟩

private theorem cast_comp {P Q R : ℕ} (h₁ : P = Q) (h₂ : Q = R) (φ : TorusField P) :
    castField h₂ (castField h₁ φ) = castField (h₁.trans h₂) φ := by
  subst Q
  subst R
  rfl

private theorem cast_cond_down (C : ObservationChain) {e n d : ℕ} (h : e = n)
    (he : e+d ≤ C.M+1) (hn : n+d ≤ C.M+1)
    (w : TorusField (C.extSide (n+d)) → ℂ) (φ : TorusField (C.extSide e)) :
    C.condExpDown e d he (fun ψ => w (castField (congrArg C.extSide (congrArg (· + d) h)) ψ)) φ =
      C.condExpDown n d hn w (castField (congrArg C.extSide h) φ) := by
  subst n
  rfl

/-- The averaged lifted test and its direct forward average
differ by the square of the relative scale times its
gradient energy. Both fields are indexed by native sites. -/
public theorem native_averaged_test_sq_le (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hLift : LiftGradient.Weak.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (hg : 0 < g) (hb : Odd b) (hb₂ : 2 ≤ b) (i d : ℕ) (hj : i+1+d ≤ M) :
    let C := depthChain b Q M mass g
    let j := i+1+d
    let hi := show 0 + (i+1) ≤ C.M+1 by change 0 + (i+1) ≤ M+1; omega
    let hs := show 0 + (j+1) ≤ C.M+1 by change 0 + (i+1+d+1) ≤ M+1; omega
    let ht := show i+1+(d+1) ≤ C.M+1 by change i+1+(d+1) ≤ M+1; omega
    let ν := C.extLaw (0+(i+1))
    ∀ (H : TorusField (C.side i) → ℝ), C.extLaw (i+1) = gibbsLaw H →
      Continuous H → HasGibbsDensity H →
    ∀ (v : TorusField (C.side j) → TorusSite (C.side j) → ℂ)
      (G : TorusSite (C.side j) → TorusField (C.side j) → TorusSite (C.side j) → ℂ),
      (∀ y, IsWeakGrad (C.extLaw (j+1)) (fun φ => v φ y) (G y)) →
      let Θ (φ : TorusField (C.side 0)) (y : TorusSite (C.side j)) :=
        C.condExpDown 0 (j+1) hs (fun ψ => v (castField (C.extSide_spins j) ψ) y) φ
      let V (φ : TorusField (C.extSide (0+(i+1)))) (y : TorusSite (C.side j)) :=
        C.condExpDown (i+1) (d+1) ht (fun ψ => v ψ y) (castField (C.extSide_spins i) φ)
      (∀ y, MemLp (fun φ => V φ y) 2 ν) ∧
      (sqNormField ν (C.condExpUpField 0 (i+1) hi Θ - V)).toReal ≤
        (Real.pi ^ 2 / 4) * (((b : ℝ)^i) / (b : ℝ)^j) ^ 2 *
          ∑ y, (sqNormField (C.extLaw (j+1)) (G y)).toReal := by
  intro C j hi hs ht ν H hH hCts hDen v G hv Θ V
  let e := 0+(i+1)+(d+1)
  have he : e = j+1 := by dsimp only [e,j]; omega
  let ho : 0+(i+1) = i+1 := Nat.zero_add _
  let v' (φ : TorusField (C.extSide e)) (y : TorusSite (C.side j)) :=
    v (castField (congrArg C.extSide he) φ) y
  let G' (y : TorusSite (C.side j)) (φ : TorusField (C.extSide e)) (x : TorusSite (C.extSide e)) :=
    G y (castField (congrArg C.extSide he) φ) (castSite (congrArg C.extSide he) x)
  have hG' (y : TorusSite (C.side j)) := cast_native_grad C he (fun φ => v φ y) (G y) (hv y)
  let H' (φ : TorusField (C.extSide (0+(i+1)))) := H (castField (C.extSide_spins i) φ)
  have hH' := cast_native_energy C ho H hH hCts hDen
  have ht' : 0+(i+1)+(d+1) ≤ C.M+1 := by change 0+(i+1)+(d+1) ≤ M+1; omega
  let Θ' (φ : TorusField (C.side 0)) (y : TorusSite (C.side j)) :=
    C.condExpDown 0 (i+1+(d+1)) (by change 0+(i+1+(d+1)) ≤ M+1; omega)
      (fun ψ => v' (castField (congrArg C.extSide (Nat.add_assoc 0 (i+1) (d+1)).symm) ψ) y) φ
  let V' (φ : TorusField (C.extSide (0+(i+1)))) (y : TorusSite (C.side j)) :=
    C.condExpDown (0+(i+1)) (d+1) ht' (fun ψ => v' ψ y) φ
  have hΘ : Θ' = Θ := by
    funext φ y
    have hlen : i+1+(d+1) = j+1 := by dsimp only [j]; omega
    have hcast {n n' : ℕ} (hn : n = n') (h₁ : 0+n ≤ C.M+1) (h₂ : 0+n' ≤ C.M+1)
        (w : TorusField (C.extSide (0+n')) → ℂ) :
        C.condExpDown 0 n h₁ (fun ψ => w (castField (congrArg C.extSide (congrArg (0 + ·) hn)) ψ)) φ =
          C.condExpDown 0 n' h₂ w φ := by subst n'; rfl
    unfold Θ' Θ
    rw [← hcast hlen (by change 0+(i+1+(d+1)) ≤ M+1; omega) hs]
    congr 2
    funext ψ
    dsimp only [v']
    have hh := cast_comp (congrArg C.extSide (Nat.add_assoc 0 (i+1) (d+1)).symm)
      (show C.extSide e = C.side j from congrArg C.extSide he) ψ
    have hh' := cast_comp (congrArg C.extSide (congrArg (0 + ·) hlen)) (C.extSide_spins j) ψ
    exact congrArg (fun x : TorusField (C.side j) => v x y) (hh.trans hh'.symm)
  have hV : V' = V := by
    funext φ y
    exact cast_cond_down C ho ht' ht (fun ψ => v ψ y) φ
  have hN := averaged_test_field_le hD hCons hLift b Q M hb hb₂ mass g hg i (d+1)
    (by omega) H' hH'.1 hH'.2.1 hH'.2.2 v' G' (fun y => (hG' y).1)
  have hVmem (y : TorusSite (C.side j)) : MemLp (fun φ => V' φ y) 2 ν :=
    (condExpDown_memLp hD hCons b Q M mass g hg (0+(i+1)) (d+1) ht'
        (fun ψ => v' ψ y) (hG' y).1.1).1
  have hRatio : C.extEll (0+(i+1)) / C.extEll e = ((b : ℝ)^i) / (b : ℝ)^j := by
    rw [he,Nat.zero_add]
    rfl
  change (sqNormField ν (C.condExpUpField 0 (i+1) hi Θ' - V')).toReal ≤
      (Real.pi ^ 2 / 4) * (C.extEll (0+(i+1)) / C.extEll e)^2 *
        ∑ y, (sqNormField (C.extLaw e) (G' y)).toReal at hN
  rw [hΘ,hV,hRatio] at hN
  have hGNorm (y : TorusSite (C.side j)) : sqNormField (C.extLaw e) (G' y) =
      sqNormField (C.extLaw (j+1)) (G y) := (hG' y).2
  simp_rw [hGNorm] at hN
  exact ⟨fun y => hV ▸ hVmem y,hN⟩

end Phi44.Proofs.TwoGrad
