import ShipBase.B2
import NewLean.Interface_Moments_v3_p435b_ag
import NewLean.Interface_Passage_p435_ag

theorem interface_of_gaussianDomination (hGD : HiggsIF.GaussianDomination) : HiggsIF.Interface where
  gaussianDomination := hGD
  gaussianMoments := HiggsIF.gaussianMoments_of_domination hGD
  torusEstimate := HiggsIF.torusEstimate_of_moments (HiggsIF.gaussianMoments_of_domination hGD)
  torusSymmetry := TorusSymP4.torusSymmetry_proved
  seminormFacts := HiggsIF.seminormFacts_proved
  passageToLimit := PassageP6.passageToLimit_proved
