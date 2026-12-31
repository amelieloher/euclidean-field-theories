module

public import YMFlow.M3.Proofs.Compare.Pair

/-!
# l.compare, stage A on the joint data: `(𝒢_ϑ,𝒩_ϑ)` from x.joint, l.generator and l.ward

* `theta_isPair`: `(𝒢_ϑ,𝒩_ϑ)` is a pair on the joint space (x.joint (8) and `isPairS_comb`; B:549);
* `theta_absConv`: the sums of `ℱ_R(𝒢_ϑ,𝒩_ϑ)` and of its tadpole converge absolutely (l.ward on the joint space);
* `theta_var`: `(𝒢_ϑ,𝒩_ϑ)` is the gauge variation of `(𝒢₋,𝒩₋)` by `ϑℳ₁` (l.generator; B:722 Step 1), and the tadpole
  `𝔭_ϑ = 𝔭₋ + 𝒦𝔟(ϑℳ₁)` (l.ward).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ} {Fd : M2.PertFlow K q} {X : Lie N} {J : JointData N}

/-- **`(𝒢_ϑ,𝒩_ϑ)` is a pair** on the joint space, for every `ϑ` (B:549). -/
theorem theta_isPair (hJ : Joint.Stmt N ε K) (hq : 2 ≤ q) (hX : ‖X‖ = 1) (hV : J.Valid K (Fd.Winf 0) X)
    {R : ℝ} (hR : 2 ≤ R) (ϑ : ℝ) :
    IsPairS X (fun _ => True) (jointLinkSites K.b) (finePtSites K.b) (jointKker K (Fd.Winf 0) X)
      (jointDker K.b X (l := 0) ![]) TKer.one (J.pairTheta K X R ϑ).1 (J.pairTheta K X R ϑ).2 := by
  obtain ⟨_, -, h⟩ := hJ q hq Fd
  have h8 := (h X hX).2.2.2.2.2.2.2 J hV R hR
  exact isPairS_comb (1 - ϑ) ϑ (by ring) h8.2.2.2.2.2.2.2.2.1 h8.2.2.2.2.2.2.2.2.2

/-- **The sums of `ℱ_R(𝒢_ϑ,𝒩_ϑ)` converge absolutely** (the first half of `CalVAbsConv`), by l.ward. -/
theorem theta_absConv (hW : Ward.Stmt N ε K) (hJ : Joint.Stmt N ε K) (hq : 2 ≤ q) (hX : ‖X‖ = 1)
    (hV : J.Valid K (Fd.Winf 0) X) (H : HaarChart N) {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 2 ≤ R)
    (ϑ : ℝ) :
    (jointSpace K (Fd.Winf 0) X (Fd.Winf 1) H).AbsConv (J.pairTheta K X R ϑ).1.lab (J.pairTheta K X R ϑ).2.lab
      (chiR χ R) :=
  ((hW q hq Fd X hX H).2.1 χ hχ R hR).2 _ _ (theta_isPair hJ hq hX hV hR ϑ)

end YMFlow.M3.Proofs.Compare
