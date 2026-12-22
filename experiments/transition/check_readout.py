"""Bounds for the noisy comparison in the supplement. Keep assertions enabled."""
from bounds import cheap, costly

if __name__ == "__main__":
    cheap(30,500,1000,125,14,.99851)
    cheap(30,500,500,125,19,.99993)
    costly(30,500,125,125,17,132,goal=1.00017)
