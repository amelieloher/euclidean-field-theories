module

public import SigmaModel.Defs.Cal.Setup
public import SigmaModel.Statements.Stiff.Inverse
public import SigmaModel.Statements.Entropy.TotalVariation

/-!
# u.cal.exterior, u.cal.residual-agree
P2:L4672–4697,L4898–4912. Fixed wall factors are cancelled before
normalizing the free-spin density, including at boundary assignments.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Compact Stiff Cal

noncomputable section

def Cal.freeSites (g : Grid) (B : Finset g.Y) : Finset g.X :=
  Finset.univ.filter fun x => g.index x ∈ B

def Cal.fixedSites (g : Grid) (B : Finset g.Y) : Finset g.X :=
  Finset.univ \ freeSites g B

def Cal.pinnedFill {g : Grid} {n : ℕ} (B : Finset g.Y)
    (u : Config (freeSites g B) n) (a : Config (fixedSites g B) n) : Config g.X n :=
  fun x => if h : x ∈ freeSites g B then u ⟨x,h⟩ else
    a ⟨x, by simp [fixedSites,h]⟩

def Cal.pinnedWeight {g : Grid} {n : ℕ} (B : Finset g.Y)
    (φ : ℝ → ℝ) (t : Tests) (b : ℝ) (U : Config g.X n → ℝ)
    (S : Config g.Y n → Config g.X n) (Z : Config g.X n × Config g.Y n → ℝ)
    (V : Config g.Y n) (a : Config (fixedSites g B) n) (u : Config (freeSites g B) n) : ℝ :=
  by
    classical
    exact let q := pinnedFill B u a
    if q ∈ chart t.τ then
      Real.exp (-b*(U q + g.Wzero φ q V + t.Dres q (S V))) * Z (q,V) *
        ∏ x ∈ freeSites g B, t.ξ (residualChord q (S V) x)
    else 0

def Cal.pinnedLaw {g : Grid} {n : ℕ} (B : Finset g.Y)
    (φ : ℝ → ℝ) (t : Tests) (b : ℝ) (U : Config g.X n → ℝ)
    (S : Config g.Y n → Config g.X n) (Z : Config g.X n × Config g.Y n → ℝ)
    (V : Config g.Y n) (a : Config (fixedSites g B) n) : Measure (Config g.X n) :=
  (normalize ((productUnif (freeSites g B) n).withDensity fun u =>
    ENNReal.ofReal (pinnedWeight B φ t b U S Z V a u))).map (fun u => pinnedFill B u a)

def Cal.pinnedAdmissible {g : Grid} {n : ℕ} (B : Finset g.Y)
    (t : Tests) (S : Config g.Y n → Config g.X n) (V : Config g.Y n)
    (a : Config (fixedSites g B) n) : Prop :=
  ∀ x : fixedSites g B, ‖(a x : Amb n) - (S V x.val : Amb n)‖ ≤ 2*t.σ

variable {s : Schedule} {hs : s.Valid}

def Cal.residual (D : Chain s hs) (r : Rules) (i : Fin s.J)
    (V : Level s true i.succ) : Measure (Level s true i.castSucc) :=
  (s.grid hs true i).conditionalFine r.φ r.t (D.b i.val) ((D.laws true).U i.castSucc)
    ((D.laws true).centres i) ((D.laws true).Zstep i) V

def Cal.pinned (D : Chain s hs) (r : Rules) (i : Fin s.J)
    (B : Finset (s.grid hs true i).Y)
    (V : Level s true i.succ) (a : Config (fixedSites (s.grid hs true i) B) s.n) :
    Measure (Level s true i.castSucc) :=
  pinnedLaw B r.φ r.t (D.b i.val) ((D.laws true).U i.castSucc)
    ((D.laws true).centres i) ((D.laws true).Zstep i) V a

/-- Positive free density and disintegration, even if the fixed wall
factors vanish. The kernel is supplied for all admissible fixed assignments.
P2:L4654,L4672,L4898–4902. -/
def CalPinnedKernel.Stmt : Prop :=
  ∀ r : Rules, r.Valid →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H → r.ChainInput D →
    ∀ i : Fin s.J, let g := s.grid hs true i
    ∀ B : Finset g.Y,
    ∃ K : Kernel (Level s true i.succ × Config (fixedSites g B) s.n)
        (Level s true i.castSucc),
      IsMarkovKernel K ∧
      ∀ V ∈ levelSupport D r.t true i.succ,
        (∀ a : Config (fixedSites g B) s.n,
          pinnedAdmissible B r.t ((D.laws true).centres i) V a →
          let w := pinnedWeight B r.φ r.t (D.b i.val) ((D.laws true).U i.castSucc)
            ((D.laws true).centres i) ((D.laws true).Zstep i) V a
          Integrable w (productUnif (freeSites g B) s.n) ∧
          0 < ∫ u, w u ∂productUnif (freeSites g B) s.n ∧
          K (V,a) = pinned D r i B V a) ∧
        let read := fun q : Level s true i.castSucc => fun x : fixedSites g B => q x.val
        (residual D r i V).map (fun q => (read q,q)) =
          ((residual D r i V).map read) ⊗ₘ (K.comap (fun a => (V,a)) (by fun_prop))

/-- Exterior comparison of pinned residual fields, P2:L4672–4691.
The margin is measured in the parent grid and includes wrapping. -/
def CalPinnedExterior.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H → r.ChainInput D →
    ∀ i : Fin s.J, let g := s.grid hs true i
    ∀ V ∈ levelSupport D r.t true i.succ,
    ∀ (A B : Finset g.Y) (radius : ℕ), A.Nonempty →
      Compact.neighbourhood A radius ⊆ B →
    ∀ (a a' : Config (fixedSites g B) s.n),
      pinnedAdmissible B r.t ((D.laws true).centres i) V a →
      pinnedAdmissible B r.t ((D.laws true).centres i) V a' →
    let read := fun q : Level s true i.castSucc => fun x : freeSites g A => q x.val
    (Bg.tv ((pinned D r i B V a).map read) ((pinned D r i B V a').map read)).toReal ≤
      C*D.b i.val*A.card*Real.exp (-c*radius)

/-- Distinct supported outputs, residual agreement before restoring histories
(P2:L4693–4697). -/
def CalResidualAgreement.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ C c : ℝ, ∃ P : ℕ, 0 < C ∧ 0 < c ∧ ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H → r.ChainInput D →
    ∀ i : Fin s.J, let g := s.grid hs true i
    ∀ V V', V ∈ levelSupport D r.t true i.succ →
      V' ∈ levelSupport D r.t true i.succ →
    ∀ (A : Finset g.Y) (radius : ℕ), A.Nonempty →
      (∀ y ∈ Compact.neighbourhood A radius, V y = V' y) →
    let read := fun q : Level s true i.castSucc => fun x : freeSites g A => q x.val
    (Bg.tv ((residual D r i V).map read) ((residual D r i V').map read)).toReal ≤
      C*(D.b i.val)^P*A.card*Real.exp (-c*radius)

end
end SigmaModel
