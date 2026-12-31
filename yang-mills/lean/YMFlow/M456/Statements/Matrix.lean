module

public import YMFlow.M456.Statements.Common

/-!
# M4: Corollary 4.3 (c.matrix), the coarse-grained matrix (04:86-100)

`YMFlow.M456.CgmMatrix.Stmt`. The proof (04:102-120) reads M2 t.energy, x.remainder, x.omission and
p.perturbative (table `m456_table.json`). M4 is this one node; its root is the node itself (01:-, the
corollary is not in Section 1).
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow

variable {N : ℕ} {ε : ℝ}

namespace M456

namespace CgmMatrix

/-- **c.matrix (i)** (04:90-93): for every `D ≥ 1` and `ε₁ > 0` there is `C` such that for every flow and every
level `m` with `U_m` defined and `β_m ≥ C`, every field `A` on the torus `Λ_m` with `|A| ≤ (log β_m)^D` (at
every link), `V = exp(β_m^{-1/2}A)` and every field `B`:
`|Hess H_m(V)(B,B) - β_m⟨B, K_mB⟩| ≤ Cβ_m^{1/2+ε₁}‖B‖²`, with `K_m` acting on the torus as the periodic kernel
(04:84; `torusKForm`) and `Hess` the second derivative of `t ↦ H_m(e^{tB}V)` (`vHess`). The constant does
not depend on `q` (part (i) does not read it). -/
def Near (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), C ≤ F.βs m →
    ∀ A : Field (Torus (F.side m)) (Lie N), (∀ e, ‖A e‖ ≤ Real.log (F.βs m) ^ D) →
    ∀ B : Field (Torus (F.side m)) (Lie N),
      |vHess (F.energyAt m hm) (expField (F.βs m ^ (-(1 / 2 : ℝ)) • A)) B -
          F.βs m * torusKForm (F.side m) (Kseq K.params m) B| ≤
        C * F.βs m ^ ((1 / 2 : ℝ) + ε₁) * vNormSq B

/-- **c.matrix (ii)** (04:94-97): for every `q ≥ 0` and `D ≥ 1` there is `C` such that for every perturbative
flow `Fd` of order `q' ≥ q` (p.perturbative; its forms `D²W_{m,h}(1)`, `h ≤ q`, are determined, 04:117 and
M2 `FlowUnique`), every flow, level `m` with `U_m` defined and link `e` of `Λ_m`:
`Σ_f (1 + |e-f|)^D |(Hess H_m(1) - Σ_{h=0}^q β_m^{1-h} D²W_{m,h}(1))(e,f)| ≤ Cβ_m^{-q}`, with the block norm
(`matOpNorm` of `blockOf`), the torus distance of links (Core `ldist`, as in (e.omission)), the matrix of the
Hessian at the flat field (`formMat`) and the forms of the actions acting as periodic kernels
(`perFormBlock` of M1 `coverForm`). -/
def Flat (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, ∀ D : ℝ, 1 ≤ D → ∃ C : ℝ, ∀ (q' : ℕ) (Fd : M2.PertFlow K q'), q ≤ q' →
    ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (e : Link (Torus (F.side m))),
      ∑ f, (1 + (ldist e f : ℝ)) ^ D *
          matOpNorm (blockOf (formMat (vHess (F.energyAt m hm) 1)) e f -
            ∑ h ∈ Finset.univ.filter (fun h : Fin (q' + 1) => (h : ℕ) ≤ q),
              F.βs m ^ (1 - (h : ℝ)) • perFormBlock (F.side m) (coverForm (Fd.W m h).a 2 (by norm_num)) e f) ≤
        C * F.βs m ^ (-(q : ℝ))

/-- **c.matrix (ii) at `q = 0`** (04:98, "For $q=0$ the sum is $\beta_mK_m$, by Proposition
p.perturbative(ii)"): for every `D ≥ 1` there is `C` such that
`Σ_f (1 + |e-f|)^D |(Hess H_m(1) - β_mK_m)(e,f)| ≤ C`, the block of `K_m` at `(e,f)` being `K_m^{Λ_m}(e,f)` times
the identity. The form read by l.localmatrix (13:22, "part (ii) of Corollary c.matrix with $q=0$"). -/
def FlatK (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (e : Link (Torus (F.side m))),
    ∑ f, (1 + (ldist e f : ℝ)) ^ D *
        matOpNorm (blockOf (formMat (vHess (F.energyAt m hm) 1)) e f -
          (F.βs m * perKern (F.side m) (F.side m) (Kseq K.params m) e f) •
            (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) ≤ C

/-- **Corollary 4.3 (c.matrix)** (04:86-100). Clause map:
* "Let $q\ge0$ be an integer, and let $D\ge1$ and $\eps>0$ be real numbers. There is~$C$, depending only on
  these numbers and~$N$" → `∀ q D ε₁, ∃ C` in each part (the parts read `(D, ε₁)` and `(q, D)`; the
  maximum of the constants serves both), before the flow;
* "Let $U_m$ be defined, and let $\Lambda_m$ be its torus" → `∀ F m (hm : F.Def m)`;
* (i) → `Near`; (ii) → `Flat`, for every perturbative flow of order at least `q`; the sentence after (ii)
  → `FlatK`;
* "$K_m$ and $D^2W_{m,h}(1)$ act on a torus as periodic kernels" (04:84) → M1 `perKern`, `perFormBlock`; the
  stated `K.KmDomain` (l.km) is asserted, so that the periodic kernel of `K_m` is the paper's (as
  `transportedKern`).
Differences: none in substance; the constant of (i) does not depend on `q`, and that of (ii) not on `ε`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  K.KmDomain ∧ Near N ε K ∧ Flat N ε K ∧ FlatK N ε K

end CgmMatrix

end M456

end YMFlow
